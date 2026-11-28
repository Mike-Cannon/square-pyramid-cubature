import Pyramid.Eliminate
import Mathlib.Tactic.IntervalCases

namespace Pyramid
noncomputable section
variable {strict : Bool}
open Exclusion

def t (p : Orbit strict) := 8*p.z-1
private def raw (s : List (Orbit strict)) (f : Orbit strict → ℝ) (k : ℕ) :=
  total s (fun p => f p * p.z^k)
def shifted (s : List (Orbit strict)) (f : Orbit strict → ℝ) (k : ℕ) :=
  total s (fun p => 315*f p * (t p)^k)

private def expansion (s : List (Orbit strict)) (f : Orbit strict → ℝ) : ℕ → ℝ
  | 0 => 315 * raw s f 0
  | 1 => -315 * raw s f 0 + 2520 * raw s f 1
  | 2 => 315 * raw s f 0 + -5040 * raw s f 1 + 20160 * raw s f 2
  | 3 => -315 * raw s f 0 + 7560 * raw s f 1 + -60480 * raw s f 2 + 161280 * raw s f 3
  | 4 => 315 * raw s f 0 + -10080 * raw s f 1 + 120960 * raw s f 2 + -645120 * raw s f 3 + 1290240 * raw s f 4
  | _ => -315 * raw s f 0 + 12600 * raw s f 1 + -201600 * raw s f 2 + 1612800 * raw s f 3 + -6451200 * raw s f 4 + 10321920 * raw s f 5

private theorem shift_eq (s : List (Orbit strict)) (f : Orbit strict → ℝ) (k : ℕ) (hk : k ≤ 5) :
    shifted s f k = expansion s f k := by
  induction s with
  | nil => interval_cases k <;> norm_num [shifted,expansion,raw,total]
  | cons p s ih =>
    interval_cases k <;> simp only [shifted,expansion,raw,total,List.map_cons,List.sum_cons,t] at *
    all_goals linear_combination ih

private theorem heightMom (r : Rule strict) (e : DegreeFive r) (k : ℕ) (hk : k ≤ 5) :
    shifted (r.centers++r.off) Orbit.mass k = H k := by
  rw [shift_eq _ _ _ hk]
  interval_cases k <;> simp only [expansion,raw,e.height 0 (by decide),e.height 1 (by decide),e.height 2 (by decide),e.height 3 (by decide),e.height 4 (by decide),e.height 5 (by decide)] <;> norm_num [beta,H,Nat.factorial]

private def radialTable : ℕ → ℝ | 0 => 84 | 1 => 28 | 2 => 116 | _ => 252
private theorem radialMom (r : Rule strict) (e : DegreeFive r) (k : ℕ) (hk : k ≤ 3) :
    shifted r.off U k = radialTable k := by
  rw [shift_eq _ _ _ (by omega)]
  interval_cases k <;> simp only [expansion,raw,e.radial 0 (by decide),e.radial 1 (by decide),e.radial 2 (by decide),e.radial 3 (by decide)] <;> norm_num [beta,radialTable,Nat.factorial]

private theorem quartMom (r : Rule strict) (e : DegreeFive r) (k : ℕ) (hk : k ≤ 1) :
    shifted r.off D k = (if k=0 then 20 else 0) ∧
    shifted r.off A k = (if k=0 then 32 else 0) := by
  rw [shift_eq _ _ _ (by omega),shift_eq _ _ _ (by omega)]
  interval_cases k <;> simp only [expansion,raw,e.mixed 0 (by decide),e.mixed 1 (by decide),
    e.difference 0 (by decide),e.difference 1 (by decide)] <;> norm_num [beta,Nat.factorial]

private theorem center_rank (s : List (Orbit strict)) (h : s.length ≤ 2) (j : ℕ) :
    hankel (shifted s Orbit.mass) j = 0 := by
  cases s with
  | nil => simp [shifted,total,hankel]
  | cons a s =>
    cases s with
    | nil => simp [shifted,total,hankel,pow_add]; ring
    | cons b s =>
      cases s with
      | nil => simp [shifted,total,hankel,pow_add]; ring
      | cons c s => simp at h

def axis (p : Orbit strict) := p.y=0
def diag (p : Orbit strict) := p.x=p.y

theorem ordered_orbits (r : Rule strict) (e : DegreeFive r) (budget : r.nodes ≤ 15) :
    ∃ x y z, r.off.Perm [x,y,z] ∧
      ((axis x ∧ axis y ∧ diag z) ∨ (diag x ∧ diag y ∧ axis z)) := by
  obtain ⟨_,p,q,b,ls,sz,ha,hd⟩ := orbit_reduction_fifteen r e budget
  have shape (w : Orbit strict) (hw : w ∈ r.off) : axis w ∨ diag w := by
    by_contra bad
    have ne : ¬(w.y=0 ∨ w.x=w.y) := bad
    have := sz w hw
    simp [Orbit.size,ne_of_gt (r.away _ hw), ne] at this
  have exclusive (w : Orbit strict) (hw : w ∈ r.off) : axis w → ¬diag w := by
    intro a d
    have := r.away _ hw
    unfold axis at a
    unfold diag at d
    linarith
  rw [ls] at *
  have p₁ : p ∈ [p,q,b] := by simp
  have q₁ : q ∈ [p,q,b] := by simp
  have b₁ : b ∈ [p,q,b] := by simp
  have rev : [p,q,b].Perm [b,q,p] := (List.reverse_perm [p,q,b]).symm
  have mid : [p,q,b].Perm [p,b,q] := (List.Perm.swap _ _ []).cons _
  change ∃ w ∈ [p,q,b], axis w at ha
  change ∃ w ∈ [p,q,b], diag w at hd
  simp only [List.exists_mem_cons_iff,List.not_mem_nil, false_and, exists_false,
    or_false] at ha hd
  rcases shape p p₁ with hp|hp <;> rcases shape q q₁ with hq|hq <;>
    rcases shape b b₁ with hb|hb
  all_goals first
    | exact ⟨p,q,b,.refl _,Or.inl ⟨hp,hq,hb⟩⟩
    | exact ⟨p,q,b,.refl _,Or.inr ⟨hp,hq,hb⟩⟩
    | exact ⟨p,b,q,mid,Or.inl ⟨hp,hb,hq⟩⟩
    | exact ⟨p,b,q,mid,Or.inr ⟨hp,hb,hq⟩⟩
    | exact ⟨b,q,p,rev,Or.inl ⟨hb,hq,hp⟩⟩
    | exact ⟨b,q,p,rev,Or.inr ⟨hb,hq,hp⟩⟩
    | rcases hd with h|h|h <;> first
      | exact (exclusive p p₁ hp h).elim
      | exact (exclusive q q₁ hq h).elim
      | exact (exclusive b b₁ hb h).elim
    | rcases ha with h|h|h <;> first
      | exact (exclusive p p₁ h hp).elim
      | exact (exclusive q q₁ h hq).elim
      | exact (exclusive b b₁ h hb).elim

def W (p : Orbit strict) := 315*p.mass*((p.x^2+p.y^2)/2)^2
private theorem Wmass (p : Orbit strict) : W p * (315*p.mass) = (315*U p)^2 := by
  unfold W U; ring

private theorem Waxis (p : Orbit strict) (h : axis p) : W p = 315*A p/4 ∧ D p = 0 := by
  unfold axis at h
  simp [W,A,D,h]; ring

private theorem Wdiag (p : Orbit strict) (h : diag p) : W p = 315*D p ∧ A p = 0 := by
  unfold diag at h
  simp [W,D,A,h]; ring

theorem arrangement_data (r : Rule strict) (e : DegreeFive r) (x y z : Orbit strict)
    (perm : r.off.Perm [x,y,z])
    (shape : (axis x ∧ axis y ∧ diag z) ∨ (diag x ∧ diag y ∧ axis z)) :
    t z = 0 ∧
    ((axis x ∧ W x + W y = 8 ∧ W z = 20) ∨ (diag x ∧ W x + W y = 20 ∧ W z = 8)) ∧
    W x*t x + W y*t y = 0 ∧
    315*U x+315*U y+315*U z=84 ∧ 315*U x*t x+315*U y*t y=28 ∧
    315*U x*(t x)^2+315*U y*(t y)^2=116 ∧ 315*U x*(t x)^3+315*U y*(t y)^3=252 := by
  have permSum (f : Orbit strict → ℝ) (k : ℕ) :
      shifted r.off f k = 315*f x*(t x)^k+315*f y*(t y)^k+315*f z*(t z)^k := by
    unfold shifted total
    rw [(perm.map _).sum_eq]
    simp [add_assoc]
  have only (f : Orbit strict → Prop) (hx : f x) (hy : f y) :
      ∀ p ∈ r.off, p ≠ z → f p := by
    intro p hp ne
    have := perm.mem_iff.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact (ne rfl).elim
  have hzMem := perm.mem_iff.mpr (show z ∈ [x,y,z] by simp)
  have hzero : t z = 0 := by
    have height : z.z = 1/8 := by
      rcases shape with ⟨hx,hy,_⟩|⟨hx,hy,_⟩
      · exact lone_diagonal_height r e z hzMem (only axis hx hy)
      · exact lone_axis_height r e z hzMem (only diag hx hy)
    norm_num [t,height]
  have quartData : ((axis x ∧ W x + W y = 8 ∧ W z = 20) ∨ (diag x ∧ W x + W y = 20 ∧ W z = 8)) ∧
      W x * t x + W y * t y = 0 := by
    obtain ⟨d₀,a₀⟩ := quartMom r e 0 (by decide)
    obtain ⟨d₁,a₁⟩ := quartMom r e 1 (by decide)
    rw [permSum] at d₀ a₀ d₁ a₁
    norm_num [hzero] at d₀ a₀ d₁ a₁
    rcases shape with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩
    · obtain ⟨wx,dx⟩ := Waxis _ hx
      obtain ⟨wy,dy⟩ := Waxis _ hy
      obtain ⟨wz,az⟩ := Wdiag _ hz
      rw [wx,wy,wz]
      simp [dx,dy,az] at d₀ a₀ a₁
      exact ⟨Or.inl ⟨hx,by linarith,by linarith⟩,by linarith⟩
    · obtain ⟨wx,ax⟩ := Wdiag _ hx
      obtain ⟨wy,ay⟩ := Wdiag _ hy
      obtain ⟨wz,dz⟩ := Waxis _ hz
      rw [wx,wy,wz]
      simp [ax,ay,dz] at d₀ a₀ d₁
      exact ⟨Or.inr ⟨hx,by linarith,by linarith⟩,by linarith⟩
  have ur (k : ℕ) (hk : k ≤ 3) := radialMom r e k hk
  simp_rw [permSum,hzero] at ur
  exact ⟨hzero,quartData.1,quartData.2,by simpa [radialTable] using ur 0 (by decide),
    by simpa [radialTable] using ur 1 (by decide), by simpa [radialTable] using ur 2 (by decide),
    by simpa [radialTable] using ur 3 (by decide)⟩

/-- Every degree-five fully square-symmetric real rule needs
at least fifteen nodes. Both three-orbit alternatives are impossible. -/
theorem degreeFive_lower_bound (r : Rule strict) (e : DegreeFive r) : 15 ≤ r.nodes := by
  by_contra! small
  have budget : r.nodes ≤ 14 := by omega
  have center := (orbit_reduction r e budget).1
  obtain ⟨x,y,z,perm,shape⟩ := ordered_orbits r e (by omega)
  have permSum (f : Orbit strict → ℝ) (k : ℕ) :
      shifted r.off f k = 315*f x*(t x)^k+315*f y*(t y)^k+315*f z*(t z)^k := by
    unfold shifted total
    rw [(perm.map _).sum_eq]
    simp [add_assoc]
  have inside (p : Orbit strict) (h : p ∈ [x,y,z]) := r.away p (perm.mem_iff.mpr h)
  have posU (p : Orbit strict) (h : p ∈ [x,y,z]) : 315*U p ≠ 0 := by
    have hx := inside p h
    unfold U
    have hr : 0 < (p.x^2 + p.y^2)/2 := by positivity
    exact mul_ne_zero (by norm_num) (mul_ne_zero p.mass_ne_zero hr.ne')
  have posW (p : Orbit strict) (h : p ∈ [x,y,z]) : W p ≠ 0 := by
    have hx := inside p h
    unfold W
    have hr : 0 < (p.x^2 + p.y^2)/2 := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) p.mass_ne_zero) (pow_ne_zero _ hr.ne')
  obtain ⟨hzero,quart,quart1,r0,r1,r2,r3⟩ := arrangement_data r e x y z perm shape
  apply impossible (t x) (t y) (315*U x) (315*U y) (315*U z) (W x) (W y)
    (W x+W y) (W z) (315*x.mass) (315*y.mass) (315*z.mass)
    (shifted r.centers Orbit.mass) (posU z (by simp)) (posW x (by simp))
    (posW y (by simp)) (quart.imp And.right And.right) rfl quart1 (Wmass x) (Wmass y) (Wmass z)
    r0 r1 r2 r3
  · intro k hk
    have ht := heightMom r e k hk
    have split : shifted (r.centers++r.off) Orbit.mass k =
        shifted r.centers Orbit.mass k + shifted r.off Orbit.mass k := by
      simp [shifted,total]
    rw [split,permSum,hzero] at ht
    simpa [add_assoc] using ht
  · exact center_rank _ center 0
  · exact center_rank _ center 1

end
end Pyramid
