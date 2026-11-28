import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Pyramid

/-- A canonical D4 orbit representative, with total orbit weight (per-node
weight is mass divided by the orbit size). -/
structure Orbit (strict : Bool := true) where
  x : ℝ
  y : ℝ
  z : ℝ
  mass : ℝ
  hy : 0 ≤ y
  hxy : y ≤ x
  hz : if strict then 0 < z else True
  interior : if strict then x < 1 - z else True
  positive : if strict then 0 < mass else mass ≠ 0

noncomputable section
variable {strict : Bool}
open Classical

theorem Orbit.mass_ne_zero (p : Orbit strict) : p.mass ≠ 0 := by
  cases strict with
  | false => exact p.positive
  | true => exact ne_of_gt p.positive

def Orbit.size (p : Orbit strict) : ℕ :=
  if p.x = 0 then 1 else if p.y = 0 ∨ p.x = p.y then 4 else 8

def count (s : List (Orbit strict)) : ℕ := (s.map Orbit.size).sum

/-- Off-centre part of the rule. Centreline orbits are stored separately. -/
structure Rule (strict : Bool := true) where
  centers : List (Orbit strict)
  off : List (Orbit strict)
  onAxis : ∀ p ∈ centers, p.x = 0
  away : ∀ p ∈ off, 0 < p.x
  distinct : ((centers ++ off).map (fun p => (p.x, p.y, p.z))).Nodup

def Rule.nodes (r : Rule strict) := r.centers.length + count r.off

def total (s : List (Orbit strict)) (f : Orbit strict → ℝ) : ℝ := (s.map f).sum

def U (p : Orbit strict) := p.mass * ((p.x^2 + p.y^2) / 2)
def D (p : Orbit strict) := p.mass * (p.x^2 * p.y^2)
def A (p : Orbit strict) := p.mass * (p.x^2 - p.y^2)^2

/-- Integral of z^k times (1-z)^n on [0,1], i.e. the beta integral. -/
def beta (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * k.factorial / (n+k+1).factorial

/-- Exact moment formulation on |x|,|y| ≤ 1-z, 0 ≤ z ≤ 1.
The four horizontal invariant basis elements are 1, (x²+y²)/2,
x²y², and (x²-y²)². Sign changes kill odd powers and coordinate swap
symmetrizes the even ones. The off-centre basis elements vanish on the centreline. -/
structure DegreeFive (r : Rule strict) : Prop where
  height : ∀ k ≤ 5, total (r.centers ++ r.off) (fun p => p.mass*p.z^k) = 4 * beta 2 k
  radial : ∀ k ≤ 3, total r.off (fun p => U p*p.z^k) = 4/3 * beta 4 k
  mixed : ∀ k ≤ 1, total r.off (fun p => D p*p.z^k) = 4/9 * beta 6 k
  difference : ∀ k ≤ 1, total r.off (fun p => A p*p.z^k) = 32/45 * beta 6 k

def Minimum (n : ℕ) : Prop :=
  (∃ r : Rule true, DegreeFive r ∧ r.nodes = n) ∧ ∀ r : Rule true, DegreeFive r → n ≤ r.nodes

private theorem splitSize {p : Orbit strict} (hp : 0 < p.x) :
    p.size = 4 ∨ p.size = 8 := by
  simp only [Orbit.size, if_neg (ne_of_gt hp)]
  split <;> simp

private theorem minCount (s : List (Orbit strict)) (h : ∀ p ∈ s, 0 < p.x) :
    4*s.length ≤ count s := by
  induction s with
  | nil => simp [count]
  | cons p t ih =>
    have h₁ := splitSize (h p (by simp))
    have h₂ := ih (fun a ha => h a (by simp [ha]))
    simp [count] at h₂ ⊢
    omega

private theorem nonzeroBalance {p : Orbit strict} (hp : 0 < p.x) (hs : p.size = 4) :
    5*A p - 8*D p ≠ 0 := by
  have shape : p.y = 0 ∨ p.x = p.y := by
    by_contra bad
    simp [Orbit.size, ne_of_gt hp, bad] at hs
  rcases shape with h | h
  · simp [A, D, h, ne_of_gt hp, p.mass_ne_zero]
  · simp [A, D, ← h, ne_of_gt hp, p.mass_ne_zero]

/-- The radial moments have positive variance, so two orbits at one
height cannot carry them. The same calculation covers fewer than two. -/
private theorem many (r : Rule strict) (e : DegreeFive r) (budget : r.nodes ≤ 15) :
    3 ≤ r.off.length := by
  have u := e.radial 0 (by decide)
  have v := e.radial 1 (by decide)
  have w := e.radial 2 (by decide)
  have d := e.mixed 0 (by decide)
  have dz := e.mixed 1 (by decide)
  have a := e.difference 0 (by decide)
  have az := e.difference 1 (by decide)
  have away := r.away
  simp only [Rule.nodes] at budget
  generalize hh : r.off = s at *
  cases s with
  | nil => norm_num [total, beta, Nat.factorial] at u
  | cons p t =>
    cases t with
    | nil =>
      norm_num [total, beta, Nat.factorial] at u v w
      rw [u] at v w
      have he : p.z = 1/6 := by linarith
      rw [he] at w
      norm_num at w
    | cons q t =>
      cases t with
      | cons b bs => simp
      | nil =>
        have sp := splitSize (away p (by simp))
        have sq := splitSize (away q (by simp))
        simp [count] at budget
        have hs : p.size = 4 ∨ q.size = 4 := by omega
        norm_num [total, beta, Nat.factorial] at u v w d dz a az
        have gb : 5*A p - 8*D p + (5*A q - 8*D q) = 0 := by linarith
        have gz : (5*A p - 8*D p)*p.z + (5*A q - 8*D q)*q.z = 0 := by linarith
        have eq : p.z = q.z := by
          have fac : (5*A p - 8*D p)*(p.z-q.z) = 0 := by
            linear_combination gz - q.z * gb
          rcases mul_eq_zero.mp fac with h | h
          · rcases hs with hs | hs
            · exact False.elim (nonzeroBalance (away p (by simp)) hs h)
            · apply False.elim
              apply nonzeroBalance (away q (by simp)) hs
              linarith
          · linarith
        rw [eq, ← add_mul] at v w
        rw [u] at v w
        have he : q.z = 1/6 := by linarith
        rw [he] at w
        norm_num at w


private theorem fourShape {p : Orbit strict} (h : p.size = 4) : p.y = 0 ∨ p.x = p.y := by
  by_contra bad
  by_cases hx : p.x = 0 <;> simp [Orbit.size, hx, bad] at h

/-- Three distinct four-point orbits, the exact centreline count, and
both axis and diagonal types present. Distinctness is in Rule.distinct. -/
theorem orbit_reduction_fifteen (r : Rule strict) (e : DegreeFive r) (budget : r.nodes ≤ 15) :
    r.centers.length + 12 = r.nodes ∧ ∃ p q b, r.off = [p,q,b] ∧
    (∀ t ∈ r.off, t.size = 4) ∧ (∃ t ∈ r.off, t.y = 0) ∧
    (∃ t ∈ r.off, t.x = t.y) := by
  have lo := many r e budget
  have ct := minCount r.off r.away
  have away := r.away
  have hm := e.mixed 0 (by decide)
  have ha := e.difference 0 (by decide)
  simp only [Rule.nodes] at budget
  generalize hh : r.off = s at *
  obtain ⟨p,q,b,rfl⟩ : ∃ p q b, s = [p,q,b] := by
    cases s with
    | nil => simp at lo
    | cons p t =>
      cases t with
      | nil => simp at lo
      | cons q t =>
        cases t with
        | nil => simp at lo
        | cons b t =>
          cases t with
          | nil => exact ⟨_, _, _, rfl⟩
          | cons c cs => simp at ct; omega
  have hp := splitSize (away p (by simp))
  have hq := splitSize (away q (by simp))
  have hb := splitSize (away b (by simp))
  simp [count] at budget
  have hp4 : p.size = 4 := by omega
  have hq4 : q.size = 4 := by omega
  have hb4 : b.size = 4 := by omega
  refine ⟨?_, p,q,b,rfl, ?_, ?_, ?_⟩
  · simp [Rule.nodes,hh,count,hp4,hq4,hb4]
  · simp [hp4, hq4, hb4]
  · by_contra! h
    have f (t : Orbit strict) (ht : t ∈ [p,q,b]) (hs : t.size = 4) : A t = 0 := by
      have eq := (fourShape hs).resolve_left (h t ht)
      simp [A, eq]
    norm_num [total, f p (by simp) hp4, f q (by simp) hq4, f b (by simp) hb4,
      beta, Nat.factorial] at ha
  · by_contra! h
    have f (t : Orbit strict) (ht : t ∈ [p,q,b]) (hs : t.size = 4) : D t = 0 := by
      have eq := (fourShape hs).resolve_right (h t ht)
      simp [D, eq]
    norm_num [total, f p (by simp) hp4, f q (by simp) hq4, f b (by simp) hb4,
      beta, Nat.factorial] at hm

theorem orbit_reduction (r : Rule strict) (e : DegreeFive r) (budget : r.nodes ≤ 14) :
    r.centers.length ≤ 2 ∧ ∃ p q b, r.off = [p,q,b] ∧
    (∀ t ∈ r.off, t.size = 4) ∧ (∃ t ∈ r.off, t.y = 0) ∧
    (∃ t ∈ r.off, t.x = t.y) := by
  obtain ⟨hc,h⟩ := orbit_reduction_fifteen r e (by omega)
  exact ⟨by omega, h⟩

private theorem total_single (s : List (Orbit strict)) (f : Orbit strict → ℝ) (p : Orbit strict)
    (unique : s.Nodup) (mem : p ∈ s) (zero : ∀ q ∈ s, q ≠ p → f q = 0) :
    total s f = f p := by
  classical
  induction s with
  | nil => simp at mem
  | cons a s ih =>
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp unique
    by_cases eq : a = p
    · subst a
      have allzero : ∀ q ∈ s, f q = 0 := fun q hq =>
        zero q (by simp [hq]) (fun h => notin (h ▸ hq))
      have em : s.map f = s.map (fun _ => (0:ℝ)) := List.map_congr_left allzero
      simp [total, em, List.sum_replicate]
    · have hm : p ∈ s := by simpa [Ne.symm eq] using mem
      have hr := ih nd hm (fun q hq => zero q (by simp [hq]))
      simp [total] at hr ⊢
      rw [zero a (by simp) eq, zero_add, hr]

/-- The unique contributor to a quartic moment with mean height 1/8
lies at that height. -/
private theorem lone_height (r : Rule strict) (p : Orbit strict) (mem : p ∈ r.off)
    (f : Orbit strict → ℝ) (c : ℝ) (hc : c ≠ 0)
    (moment : ∀ k ≤ 1, total r.off (fun t => f t*t.z^k) = c * beta 6 k)
    (vanish : ∀ q ∈ r.off, q ≠ p → f q = 0) : p.z = 1/8 := by
  have nd : r.off.Nodup := (List.nodup_append.mp r.distinct.of_map).2.1
  have momentAt (k : ℕ) (hk : k ≤ 1) := (total_single r.off
    (fun t => f t*t.z^k) p nd mem (by
      intro q hq ne; simp [vanish q hq ne])).symm.trans (moment k hk)
  have h₀ := momentAt 0 (by decide)
  have h₁ := momentAt 1 (by decide)
  norm_num [beta, Nat.factorial] at h₀ h₁
  have hz : c * (p.z - 1/8) = 0 := by
    linear_combination 7*h₁ - 7*p.z*h₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)

theorem lone_diagonal_height (r : Rule strict) (e : DegreeFive r) (p : Orbit strict) (h : p ∈ r.off)
    (others : ∀ q ∈ r.off, q ≠ p → q.y = 0) : p.z = 1/8 :=
  lone_height r p h D (4/9) (by norm_num) e.mixed (by
    intro q hq ne; simp [D, others q hq ne])

theorem lone_axis_height (r : Rule strict) (e : DegreeFive r) (p : Orbit strict) (h : p ∈ r.off)
    (others : ∀ q ∈ r.off, q ≠ p → q.x = q.y) : p.z = 1/8 :=
  lone_height r p h A (32/45) (by norm_num) e.difference (by
    intro q hq ne; simp [A, others q hq ne])

end
end Pyramid

namespace Pyramid
noncomputable section
variable {strict : Bool}
open Classical

/-- Average x^i y^j under the eight horizontal square symmetries.
Odd powers cancel in sign pairs; swapping x and y accounts for the half sum. -/
def orbitMonomial (p : Orbit strict) (i j k : ℕ) : ℝ :=
  if i % 2 = 0 ∧ j % 2 = 0 then
    p.mass * ((p.x^i * p.y^j + p.y^i * p.x^j)/2) * p.z^k else 0

def volumeMoment (i j k : ℕ) : ℝ :=
  if i % 2 = 0 ∧ j % 2 = 0 then
    4 / (((i:ℝ)+1) * ((j:ℝ)+1)) * beta (i+j+2) k else 0

def MonomialExact (r : Rule strict) : Prop :=
  ∀ i j k : ℕ, i+j+k ≤ 5 →
    total (r.centers ++ r.off) (fun p => orbitMonomial p i j k) = volumeMoment i j k

private theorem total_zero (s : List (Orbit strict)) (f : Orbit strict → ℝ)
    (h : ∀ p ∈ s, f p = 0) : total s f = 0 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    have := ih (fun p hp => h p (by simp [hp]))
    simpa [total, h a (by simp)] using this

private theorem fullTotal (r : Rule strict) (f : Orbit strict → ℝ) (h : ∀ p ∈ r.centers, f p = 0) :
    total (r.centers ++ r.off) f = total r.off f := by
  have hz := total_zero _ _ h
  simp [total] at hz ⊢
  exact hz

private theorem total_quartic (s : List (Orbit strict)) (k : ℕ) :
    total s (fun p => p.mass*((p.x^4+p.y^4)/2)*p.z^k) =
    total s (fun p => A p*p.z^k)/2 + total s (fun p => D p*p.z^k) := by
  induction s with
  | nil => simp [total]
  | cons a t ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    unfold A D
    ring

private theorem cy (r : Rule strict) (p : Orbit strict) (h : p ∈ r.centers) : p.y = 0 := by
  have := r.onAxis p h
  linarith [p.hy, p.hxy]

private theorem fullU (r : Rule strict) (k : ℕ) :
    total (r.centers ++ r.off) (fun p => U p*p.z^k) = total r.off (fun p => U p*p.z^k) :=
  fullTotal r (fun p => U p*p.z^k) (by
    intro p hp; simp [U, r.onAxis p hp, cy r p hp])
private theorem fullD (r : Rule strict) (k : ℕ) :
    total (r.centers ++ r.off) (fun p => D p*p.z^k) = total r.off (fun p => D p*p.z^k) :=
  fullTotal r (fun p => D p*p.z^k) (by
    intro p hp; simp [D, r.onAxis p hp])
private theorem fullA (r : Rule strict) (k : ℕ) :
    total (r.centers ++ r.off) (fun p => A p*p.z^k) = total r.off (fun p => A p*p.z^k) :=
  fullTotal r (fun p => A p*p.z^k) (by
    intro p hp; simp [A, r.onAxis p hp, cy r p hp])

/-- The 14 reduced scalar equations are equivalent to all 56 ordinary
monomial moment equations, including the odd monomials. -/
theorem reduced_iff_monomials (r : Rule strict) : DegreeFive r ↔ MonomialExact r := by
  have co (k : ℕ) : (fun (p : Orbit strict) => orbitMonomial p 0 0 k) = fun p => p.mass*p.z^k := by
    funext p; norm_num [orbitMonomial]
  have uu (k : ℕ) : (fun (p : Orbit strict) => orbitMonomial p 2 0 k) = fun p => U p*p.z^k := by
    funext p; simp [orbitMonomial,U]
  have dd (k : ℕ) : (fun (p : Orbit strict) => orbitMonomial p 2 2 k) = fun p => D p*p.z^k := by
    funext p; simp only [orbitMonomial, D, show 2%2=0 by decide, and_self, if_true]; ring
  have aa (k : ℕ) : (fun (p : Orbit strict) => orbitMonomial p 4 0 k) =
      fun p => p.mass*((p.x^4+p.y^4)/2)*p.z^k := by
    funext p; simp [orbitMonomial]
  have swap (i j k : ℕ) : (fun (p : Orbit strict) => orbitMonomial p i j k) = fun p => orbitMonomial p j i k := by
    funext p; simp [orbitMonomial, and_comm, mul_comm, add_comm]
  constructor
  · intro e i j k hk
    by_cases he : i%2 = 0 ∧ j%2 = 0
    · obtain h|h|h|h|h|h : (i=0 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=0 ∧ j=2) ∨
          (i=2 ∧ j=2) ∨ (i=4 ∧ j=0) ∨ (i=0 ∧ j=4) := by omega
      all_goals obtain ⟨rfl,rfl⟩ := h
      · rw [co]; simpa [volumeMoment] using e.height k (by omega)
      · rw [uu,fullU]; rw [e.radial k (by omega)]; norm_num [volumeMoment]
      · rw [swap 0 2,uu,fullU]; rw [e.radial k (by omega)]; norm_num [volumeMoment]
      · rw [dd,fullD]; convert e.mixed k (by omega) using 1; norm_num [volumeMoment]
      · rw [aa,total_quartic,fullA,fullD,e.difference k (by omega),e.mixed k (by omega)]
        norm_num [volumeMoment]; ring
      · rw [swap 0 4,aa,total_quartic,fullA,fullD,e.difference k (by omega),e.mixed k (by omega)]
        norm_num [volumeMoment]; ring
    · simp only [volumeMoment, if_neg he]
      apply total_zero
      intro p _; simp [orbitMonomial,he]
  · intro h
    constructor
    · intro k hk
      have := h 0 0 k (by omega)
      simpa [co,volumeMoment] using this
    · intro k hk
      have := h 2 0 k (by omega)
      rw [uu,fullU] at this
      convert this using 1; norm_num [volumeMoment]
    · intro k hk
      have hm := h 2 2 k (by omega)
      rw [dd,fullD] at hm
      convert hm using 1; norm_num [volumeMoment]
    · intro k hk
      have hm := h 2 2 k (by omega)
      have ha := h 4 0 k (by omega)
      rw [dd,fullD] at hm
      rw [aa,total_quartic,fullA,fullD] at ha
      norm_num [volumeMoment] at hm ha
      linarith

end
end Pyramid

namespace Pyramid
open MeasureTheory
noncomputable section
variable {strict : Bool}
open scoped Interval

theorem beta_integral (n k : ℕ) :
    (∫ z : ℝ in 0..1, z^k * (1-z)^n) = beta n k := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hb := Complex.betaIntegral_eq_Gamma_mul_div ((k:ℂ)+1) ((n:ℂ)+1)
    (by simp; positivity) (by simp; positivity)
  have hsum : (k:ℂ)+1+(n+1) = ((n+k+1:ℕ):ℂ)+1 := by push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at hb
  simpa [Complex.betaIntegral, beta, mul_comm] using hb

/-- The (unnormalized) Euclidean volume integral, with square cross-sections. -/
def integrate (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ z : ℝ in 0..1, ∫ x : ℝ in -(1-z)..(1-z), ∫ y : ℝ in -(1-z)..(1-z), f x y z

private theorem symmetric_power (h : ℝ) (i : ℕ) :
    (∫ x : ℝ in -h..h, x^i) =
    if i%2 = 0 then 2*h^(i+1)/((i:ℝ)+1) else 0 := by
  rw [integral_pow]
  split
  next he =>
    have ho : Odd (i+1) := ⟨i/2, by omega⟩
    rw [ho.neg_pow]; ring
  next he =>
    have ho : Even (i+1) := ⟨(i+1)/2, by omega⟩
    rw [ho.neg_pow]; simp

theorem integrate_monomial (i j k : ℕ) :
    integrate (fun x y z => x^i*y^j*z^k) = volumeMoment i j k := by
  unfold integrate
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, symmetric_power]
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0
  all_goals simp [hi, hj, volumeMoment]
  have eq (z : ℝ) :
      2*(1-z)^(i+1)/((i:ℝ)+1) * (2*(1-z)^(j+1)/((j:ℝ)+1)) * z^k =
      (4/(((i:ℝ)+1)*((j:ℝ)+1))) * (z^k*(1-z)^(i+j+2)) := by
    simp only [pow_add, pow_one, div_eq_mul_inv, mul_inv_rev]; ring
  rw [← beta_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  exact eq z

/-- Exactness for the monomial basis against the actual iterated volume integral. -/
theorem reduced_iff_integral (r : Rule strict) : DegreeFive r ↔
    ∀ i j k : ℕ, i+j+k ≤ 5 →
    total (r.centers ++ r.off) (fun p => orbitMonomial p i j k) =
      integrate (fun x y z => x^i*y^j*z^k) := by
  simp_rw [integrate_monomial]
  exact reduced_iff_monomials r

end
end Pyramid

namespace Pyramid
noncomputable section
variable {strict : Bool}

/-- Weighted average over the eight actions: independent horizontal sign
changes and an optional swap. Stabilizers merely repeat identical terms. -/
def evaluateOrbit (p : Orbit strict) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  let signs (a b : ℝ) := f a b p.z + f (-a) b p.z + f a (-b) p.z + f (-a) (-b) p.z
  p.mass * (signs p.x p.y + signs p.y p.x) / 8

private theorem parity_pow (x : ℝ) (n : ℕ) :
    (-x)^n = if n%2=0 then x^n else -(x^n) := by
  split
  next h => exact (show Even n from ⟨n/2,by omega⟩).neg_pow x
  next h => exact (show Odd n from ⟨n/2,by omega⟩).neg_pow x

theorem evaluateOrbit_monomial (p : Orbit strict) (i j k : ℕ) :
    evaluateOrbit p (fun x y z => x^i*y^j*z^k) = orbitMonomial p i j k := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;>
    simp [evaluateOrbit, orbitMonomial, parity_pow, hi, hj]
  ring

theorem geometric_exactness (r : Rule strict) : DegreeFive r ↔
    ∀ i j k : ℕ, i+j+k ≤ 5 →
    total (r.centers ++ r.off) (fun p => evaluateOrbit p (fun x y z => x^i*y^j*z^k)) =
      integrate (fun x y z => x^i*y^j*z^k) := by
  simp_rw [evaluateOrbit_monomial]
  exact reduced_iff_integral r

end
end Pyramid
