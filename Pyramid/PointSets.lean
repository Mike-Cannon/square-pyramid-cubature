import Pyramid.Geometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Perm.Basic

namespace Pyramid
noncomputable section
variable {strict : Bool}
open Classical
abbrev Point := ℝ × ℝ × ℝ

def images (q : Point) : Finset Point :=
  let (x,y,z) := q
  {(x,y,z),(-x,y,z),(x,-y,z),(-x,-y,z),(y,x,z),(-y,x,z),(y,-x,z),(-y,-x,z)}

def canonical (q : Point) : Point :=
  (max |q.1| |q.2.1|, min |q.1| |q.2.1|, q.2.2)

def Orbit.pos (p : Orbit strict) : Point := (p.x,p.y,p.z)

theorem canonical_mem {p q : Point} (h : q ∈ images p) : canonical q = canonical p := by
  rcases p with ⟨x,y,z⟩
  simp only [images, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst q <;> simp [canonical,max_comm,min_comm]

theorem mem_canonical (p : Point) : p ∈ images (canonical p) ∧ canonical p ∈ images p := by
  rcases p with ⟨x,y,z⟩
  by_cases h : |x| ≤ |y| <;>
    simp only [canonical, images, max_def, min_def, h, if_true, if_false]
  all_goals
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
      simp [abs_of_nonneg, abs_of_nonpos, hx, hy]

@[simp] theorem Orbit.canonical_pos (p : Orbit strict) : canonical p.pos = p.pos := by
  simp [canonical, Orbit.pos, abs_of_nonneg p.hy, abs_of_nonneg (p.hy.trans p.hxy),
    max_eq_left p.hxy,min_eq_right p.hxy]

/-- Finite weighted support given in ordinary coordinates. Symmetry quantifies
over all eight signed permutations, including points with a stabilizer. -/
structure PointRule (strict : Bool := true) where
  support : Finset Point
  weight : Point → ℝ
  positive : ∀ q ∈ support, if strict then 0 < weight q else weight q ≠ 0
  interior : ∀ q ∈ support, if strict then 0 < q.2.2 ∧ max |q.1| |q.2.1| < 1-q.2.2 else True
  symmetric : ∀ p ∈ support, ∀ q ∈ images p, q ∈ support ∧ weight q = weight p

def PointRule.eval (s : PointRule strict) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ p ∈ s.support, s.weight p * f p.1 p.2.1 p.2.2

/-- Enumerating the actual distinct points accounts for stabilizer multiplicities. -/
theorem orbit_enumeration (p : Orbit strict) (f : ℝ → ℝ → ℝ → ℝ) :
    (images p.pos).card = p.size ∧
    (∑ q ∈ images p.pos, p.mass / (p.size : ℝ) * f q.1 q.2.1 q.2.2) = evaluateOrbit p f := by
  obtain ⟨x,y,z,m,hy,hxy,hz,hI,hm⟩ := p
  by_cases hx : x = 0
  · subst x
    have : y = 0 := by linarith
    subst y
    simp [Orbit.pos,images,Orbit.size,evaluateOrbit]
    ring
  by_cases hy0 : y = 0
  · subst y
    have hn : -x ≠ x := by linarith [lt_of_le_of_ne hxy (Ne.symm hx)]
    simp [Orbit.pos,images,Orbit.size,evaluateOrbit,hx,Ne.symm hx,hn,Ne.symm hn,
      Finset.sum_insert, Finset.card_insert_of_notMem]
    ring
  by_cases he : x = y
  · subst y
    have hn : -x ≠ x := by linarith [lt_of_le_of_ne hy (Ne.symm hx)]
    simp [Orbit.pos,images,Orbit.size,evaluateOrbit,hx,hn,Ne.symm hn,
      Finset.sum_insert, Finset.card_insert_of_notMem]
    ring
  have xpos : 0 < x := lt_of_le_of_ne (hy.trans hxy) (Ne.symm hx)
  have ypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have nx : -x ≠ x := by linarith
  have ny : -y ≠ y := by linarith
  have nxy : -x ≠ y := by linarith
  have nyx : -y ≠ x := by linarith
  simp [Orbit.pos,images,Orbit.size,evaluateOrbit,hx,hy0,he,Ne.symm he,
    nx,ny,nxy,nyx,Ne.symm nx,Ne.symm ny,Ne.symm nxy,Ne.symm nyx,
    Finset.sum_insert, Finset.card_insert_of_notMem]
  ring


theorem mem_images_iff (p : Orbit strict) (q : Point) :
    q ∈ images p.pos ↔ canonical q = p.pos :=
  ⟨fun h => (canonical_mem h).trans p.canonical_pos, fun h => h ▸ (mem_canonical q).1⟩

def Rule.blocks (r : Rule strict) : Finset (Orbit strict) := (r.centers ++ r.off).toFinset

private theorem pos_inj (r : Rule strict) : Set.InjOn Orbit.pos (r.blocks : Set (Orbit strict)) := by
  have h := List.inj_on_of_nodup_map r.distinct
  simpa [Rule.blocks, Orbit.pos, Set.InjOn] using h

private theorem disjoint_images (r : Rule strict) :
    (r.blocks : Set (Orbit strict)).PairwiseDisjoint (fun p => images p.pos) := by
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro q h₁ h₂
  exact ne (pos_inj r ha hb (((mem_images_iff a q).mp h₁).symm.trans ((mem_images_iff b q).mp h₂)))

private theorem sum_blocks {M : Type*} [AddCommMonoid M] (r : Rule strict) (f : Orbit strict → M) :
    ∑ p ∈ r.blocks, f p = ((r.centers ++ r.off).map f).sum := by
  have nd := r.distinct.of_map
  generalize he : r.centers ++ r.off = l at nd ⊢
  unfold Rule.blocks
  rw [he]
  clear he
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp nd
    simp [hn, ih nd]

/-- The support and the per-node weights agree on every orbit. -/
structure Represents (r : Rule strict) (s : PointRule strict) : Prop where
  support : s.support = r.blocks.biUnion (fun p => images p.pos)
  weights : ∀ p ∈ r.blocks, ∀ q ∈ images p.pos, s.weight q = p.mass / p.size

theorem Represents.card {r : Rule strict} {s : PointRule strict} (h : Represents r s) :
    s.support.card = r.nodes := by
  rw [h.support, Finset.card_biUnion (disjoint_images r)]
  simp_rw [(orbit_enumeration _ (fun _ _ _ => 0)).1]
  rw [sum_blocks, List.map_append, List.sum_append]
  have eq : r.centers.map Orbit.size = r.centers.map (fun _ => 1) :=
    List.map_congr_left (fun p hp => by simp [Orbit.size,r.onAxis p hp])
  simp [eq, Rule.nodes,count]

theorem Represents.eval {r : Rule strict} {s : PointRule strict} (h : Represents r s)
    (f : ℝ → ℝ → ℝ → ℝ) :
    s.eval f = total (r.centers ++ r.off) (fun p => evaluateOrbit p f) := by
  unfold PointRule.eval total
  rw [h.support, Finset.sum_biUnion (disjoint_images r), ← sum_blocks]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← (orbit_enumeration p f).2]
  exact Finset.sum_congr rfl (fun q hq => by rw [h.weights p hp q hq])

/-- Expand canonical orbits into a finite set of distinct weighted points. -/
theorem Rule.realize (r : Rule strict) : ∃ s, Represents r s := by
  let supp := r.blocks.biUnion (fun p => images p.pos)
  let belongs (q : Point) (p : Orbit strict) := p ∈ r.blocks ∧ q ∈ images p.pos
  let w (q : Point) := if h : ∃ p, belongs q p then h.choose.mass / h.choose.size else 0
  have value {p : Orbit strict} {q : Point} (hp : p ∈ r.blocks) (hq : q ∈ images p.pos) :
      w q = p.mass / p.size := by
    have h : ∃ a, belongs q a := ⟨p,hp,hq⟩
    have unique : h.choose = p := pos_inj r h.choose_spec.1 hp
      (((mem_images_iff _ _).mp h.choose_spec.2).symm.trans ((mem_images_iff _ _).mp hq))
    simp [w,h,unique]
  refine ⟨{support := supp, weight := w, positive := ?_, interior := ?_, symmetric := ?_},
    rfl, fun _ hp _ hq => value hp hq⟩
  · intro q hq
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hq
    rw [value hp h]
    have hs : 0 < p.size := by unfold Orbit.size; split_ifs <;> decide
    cases strict with
    | true => exact div_pos p.positive (by exact_mod_cast hs)
    | false => exact div_ne_zero p.mass_ne_zero (by exact_mod_cast hs.ne')
  · intro q hq
    obtain ⟨p,_,h⟩ := Finset.mem_biUnion.mp hq
    have eq := (mem_images_iff _ _).mp h
    cases strict with
    | false => trivial
    | true => exact ⟨(congrArg (fun v : Point => v.2.2) eq).symm ▸ p.hz,
      by change (canonical q).1 < 1 - (canonical q).2.2; rw [eq]; exact p.interior⟩
  · intro q hq v hv
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hq
    have hv' := (mem_images_iff p v).mpr ((canonical_mem hv).trans ((mem_images_iff _ _).mp h))
    exact ⟨Finset.mem_biUnion.mpr ⟨p,hp,hv'⟩,(value hp hv').trans (value hp h).symm⟩

set_option maxHeartbeats 1000000 in
/-- Recover the orbits of an arbitrary finite symmetric point rule. -/
theorem PointRule.compress (s : PointRule strict) : ∃ r, Represents r s := by
  let keys := s.support.image canonical
  have keyinfo (v : {q // q ∈ keys}) :
      v.val ∈ s.support ∧ 0 ≤ v.val.2.1 ∧ v.val.2.1 ≤ v.val.1 ∧ canonical v.val = v.val := by
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp v.property
    rw [← eq]
    refine ⟨(s.symmetric q hq _ (mem_canonical q).2).1, le_min (abs_nonneg _) (abs_nonneg _),
      (min_le_left _ _).trans (le_max_left _ _), canonical_mem (mem_canonical q).2⟩
  let make (v : {q // q ∈ keys}) : Orbit strict := {
    x := v.val.1, y := v.val.2.1, z := v.val.2.2
    mass := s.weight v.val * (images v.val).card
    hy := (keyinfo v).2.1, hxy := (keyinfo v).2.2.1
    hz := by cases strict with
             | false => trivial
             | true => exact (s.interior _ (keyinfo v).1).1
    interior := by
      cases strict with
      | false => trivial
      | true =>
       have h := (s.interior _ (keyinfo v).1).2
       change (canonical v.val).1 < _ at h
       rwa [(keyinfo v).2.2.2] at h
    positive := by
      have hc : 0 < ((images v.val).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨_,(mem_canonical v.val).2⟩
      cases strict with
      | true => exact mul_pos (s.positive _ (keyinfo v).1) hc
      | false => exact mul_ne_zero (s.positive _ (keyinfo v).1) hc.ne'  }
  let l := keys.attach.toList.map make
  have positions : l.map Orbit.pos = keys.attach.toList.map Subtype.val := by
    unfold l
    rw [List.map_map]
    rfl
  have nd : (l.map Orbit.pos).Nodup := positions ▸
    (keys.attach.nodup_toList.map Subtype.val_injective)
  let pred (p : Orbit strict) := decide (p.x = 0)
  have perm := List.filter_append_perm pred l
  let r : Rule strict := {
    centers := l.filter pred, off := l.filter (fun p => !pred p)
    onAxis := by simp [pred]
    away := by
      intro p hp
      have hn : p.x ≠ 0 := by simpa [pred] using (List.mem_filter.mp hp).2
      exact lt_of_le_of_ne (p.hy.trans p.hxy) hn.symm
    distinct := (perm.map Orbit.pos).nodup_iff.mpr nd }
  have members (p : Orbit strict) : p ∈ r.blocks ↔ ∃ v, make v = p := by
    change p ∈ ((l.filter pred) ++ (l.filter (fun p => !pred p))).toFinset ↔ _
    rw [List.mem_toFinset, perm.mem_iff]
    simp [l]
  refine ⟨r, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      let v : {q // q ∈ keys} := ⟨canonical q,Finset.mem_image_of_mem _ hq⟩
      exact Finset.mem_biUnion.mpr ⟨make v,(members _).mpr ⟨_,rfl⟩,(mem_canonical q).1⟩
    · intro h
      obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,rfl⟩ := (members _).mp hp
      exact (s.symmetric _ (keyinfo v).1 _ hq).1
  · intro p hp q hq
    obtain ⟨v,rfl⟩ := (members _).mp hp
    have hw := (s.symmetric _ (keyinfo v).1 q hq).2
    have hc : (images v.val).card = (make v).size :=
      (orbit_enumeration (make v) (fun _ _ _ => 0)).1
    have hn : (images v.val).card ≠ 0 := Finset.card_ne_zero.mpr ⟨_,(mem_canonical v.val).2⟩
    change s.weight q = s.weight v.val * ((images v.val).card : ℝ) / _
    rw [hw, ← hc, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
end
end Pyramid
