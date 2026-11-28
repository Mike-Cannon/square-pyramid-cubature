import Pyramid.PointSets
import Pyramid.SecondWitness
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace Pyramid
noncomputable section
variable {strict : Bool}
open MeasureTheory
abbrev Poly := MvPolynomial (Fin 3) ℝ

def Poly.value (P : Poly) (x y z : ℝ) : ℝ := MvPolynomial.eval ![x,y,z] P

def PointRule.Exact (s : PointRule strict) : Prop :=
  ∀ P : Poly, P.totalDegree ≤ 5 → s.eval P.value = integrate P.value

private def term (d : Fin 3 →₀ ℕ) (x y z : ℝ) := x^(d 0) * y^(d 1) * z^(d 2)

private theorem expansion (P : Poly) (x y z : ℝ) :
    P.value x y z = ∑ d ∈ P.support, P.coeff d * term d x y z := by
  simp [Poly.value,MvPolynomial.eval_eq', Fin.prod_univ_succ,term,mul_assoc]

private theorem bound {P : Poly} {d : Fin 3 →₀ ℕ} (h : d ∈ P.support) :
    d 0 + d 1 + d 2 ≤ P.totalDegree := by
  have hl := MvPolynomial.le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (by simp)] at hl
  simpa [Fin.sum_univ_succ,add_assoc] using hl

private theorem inner (d : Fin 3 →₀ ℕ) (c x z : ℝ) :
    (∫ y : ℝ in -(1-z)..(1-z), c * term d x y z) =
    c * (x^(d 0) * ((1-z)^(d 1+1) - (-(1-z))^(d 1+1)) / ((d 1 : ℝ)+1) * z^(d 2)) := by
  simp only [term,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,integral_pow]
  ring

private theorem outer_cont (d : Fin 3 →₀ ℕ) (c : ℝ) :
    Continuous (fun z : ℝ => ∫ x : ℝ in -(1-z)..(1-z),
      ∫ y : ℝ in -(1-z)..(1-z), c * term d x y z) := by
  simp_rw [inner]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_div, integral_pow]
  fun_prop

private theorem integral_expansion (P : Poly) :
    integrate P.value = ∑ d ∈ P.support, P.coeff d * integrate (term d) := by
  unfold integrate
  simp_rw [expansion]
  have innerSum (x z : ℝ) := intervalIntegral.integral_finsetSum
    (μ := volume) (s := P.support) (a := -(1-z)) (b := 1-z)
    (f := fun d y => P.coeff d * term d x y z)
    (fun d _ => (by unfold term; fun_prop : Continuous _).intervalIntegrable ..)
  simp_rw [innerSum]
  have middleSum (z : ℝ) := intervalIntegral.integral_finsetSum
    (μ := volume) (s := P.support) (a := -(1-z)) (b := 1-z)
    (f := fun d x => ∫ y : ℝ in -(1-z)..(1-z), P.coeff d * term d x y z)
    (fun d _ => (by simp_rw [inner]; fun_prop : Continuous _).intervalIntegrable ..)
  simp_rw [middleSum]
  rw [intervalIntegral.integral_finsetSum (fun d _ => (outer_cont d (P.coeff d)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_const_mul]

theorem Represents.exact_iff {r : Rule strict} {s : PointRule strict} (h : Represents r s) :
    s.Exact ↔ DegreeFive r := by
  rw [geometric_exactness]
  constructor
  · intro he i j k hk
    let P : Poly := (MvPolynomial.X (0 : Fin 3))^i * (MvPolynomial.X (1 : Fin 3))^j *
      (MvPolynomial.X (2 : Fin 3))^k
    have hd : P.totalDegree ≤ 5 := by
      apply (MvPolynomial.totalDegree_mul ..).trans
      apply (Nat.add_le_add_right (MvPolynomial.totalDegree_mul ..) _).trans
      simpa [MvPolynomial.totalDegree_X_pow] using hk
    have hv : P.value = fun x y z => x^i*y^j*z^k := by
      funext x y z
      simp [Poly.value,P]
    have e := he P hd
    rwa [hv,h.eval] at e
  · intro hm P hp
    rw [integral_expansion]
    unfold PointRule.eval
    simp_rw [expansion, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have eq : s.eval (term d) = integrate (term d) :=
      (h.eval (term d)).trans (hm (d 0) (d 1) (d 2) ((bound hd).trans hp))
    rw [← eq, PointRule.eval, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Sharp minimum for arbitrary finite symmetric weighted point supports and
actual evaluation of real multivariate polynomials against pyramid volume. -/
theorem point_minimum_fifteen :
    (∃ s : PointRule, s.Exact ∧ s.support.card = 15) ∧
    ∀ s : PointRule, s.Exact → 15 ≤ s.support.card := by
  constructor
  · obtain ⟨r,e,n⟩ := Witness15.exists_rule
    obtain ⟨s,h⟩ := r.realize
    exact ⟨s,h.exact_iff.mpr e,h.card.trans n⟩
  · intro s e
    obtain ⟨r,h⟩ := s.compress
    rw [h.card]
    exact degreeFive_lower_bound r (h.exact_iff.mp e)


/-- The lower bound on actual points, with arbitrary real coordinates and weights.
Even zero-weight entries are permitted in the input node set. -/
theorem symmetric_lower_bound (S : Finset Point) (w : Point → ℝ)
    (symm : ∀ p ∈ S, ∀ q ∈ images p, q ∈ S ∧ w q = w p)
    (exactness : ∀ P : Poly, P.totalDegree ≤ 5 →
      ∑ q ∈ S, w q * P.value q.1 q.2.1 q.2.2 = integrate P.value) :
    15 ≤ (S.filter fun p => w p ≠ 0).card := by
  classical
  let s : PointRule false := {
    support := S.filter fun p => w p ≠ 0
    weight := w
    positive := fun _ h => (Finset.mem_filter.mp h).2
    interior := fun _ _ => trivial
    symmetric := by
      intro p hp q hq
      obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hp
      obtain ⟨mem,eq⟩ := symm p hm q hq
      exact ⟨Finset.mem_filter.mpr ⟨mem,eq ▸ hw⟩,eq⟩ }
  have e : s.Exact := by
    intro P hp
    refine Eq.trans ?_ (exactness P hp)
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have zero : w q = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hq,h⟩)
    simp [s,zero]
  obtain ⟨r,h⟩ := s.compress
  exact h.card.symm ▸ degreeFive_lower_bound r (h.exact_iff.mp e)

/-- Both arrangements attain the minimum on concrete point supports. With
axisPair=true the repeated pair is horizontal-axis; false gives a diagonal pair. -/
theorem point_fifteen_both_arrangements (axisPair : Bool) :
    ∃ (s : PointRule) (r : Rule), Represents r s ∧ s.Exact ∧ s.support.card = 15 ∧
      r.centers.length = 3 ∧ ∃ a b c, r.off = [a,b,c] ∧
        a.y = (if axisPair then 0 else a.x) ∧ b.y = (if axisPair then 0 else b.x) ∧
        c.y = (if axisPair then c.x else 0) := by
  cases axisPair
  · obtain ⟨r,e,n,a,b,c,off,ha,hb,hc⟩ := Witness15.exists_diagonal_pair
    obtain ⟨s,h⟩ := r.realize
    refine ⟨s,r,h,h.exact_iff.mpr e,h.card.trans n,?_,a,b,c,off,ha,hb,hc⟩
    have ap := r.away a (by simp [off])
    have bp := r.away b (by simp [off])
    have cp := r.away c (by simp [off])
    simp [Rule.nodes,off,count,Orbit.size,ap.ne',bp.ne',cp.ne',ha,hb,hc] at n
    omega
  · obtain ⟨r,e,n,a,b,c,off,ha,hb,hc⟩ := SecondWitness.exists_rule
    obtain ⟨s,h⟩ := r.realize
    refine ⟨s,r,h,h.exact_iff.mpr e,h.card.trans n,?_,a,b,c,off,ha,hb,hc⟩
    have ap := r.away a (by simp [off])
    have bp := r.away b (by simp [off])
    have cp := r.away c (by simp [off])
    simp [Rule.nodes,off,count,Orbit.size,ap.ne',bp.ne',cp.ne',ha,hb,hc] at n
    omega
end
end Pyramid
