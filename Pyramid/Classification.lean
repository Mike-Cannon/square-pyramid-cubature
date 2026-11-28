import Pyramid.ParameterIntervals
import Pyramid.ParameterRules

namespace Pyramid
open Parameter

/-- Complete classification up to equality of the finite weighted support.
An exact minimizer has a unique branch and lower shifted height. Every
parameter in the two specified open intervals gives a unique point rule. -/
theorem classify_positive_minimizers :
    ∃ α β γ : ℝ,
      (-931/1000 < α ∧ α < -930/1000 ∧ axisPolynomial α=0) ∧
      (-512/1000 < β ∧ β < -511/1000 ∧ diagonalPolynomial β=0) ∧
      (-445/1000 < γ ∧ γ < -444/1000 ∧ diagonalPolynomial γ=0) ∧
      (∀ (axis : Bool) (p : ℝ),
        (if axis then -1<p ∧ p<α else β<p ∧ p<γ) ↔
        (-1<p ∧ p<0 ∧ ∃ s : PointRule, representsParameter axis p s)) ∧
      (∀ s : PointRule, s.Exact → s.support.card=15 →
        ∃ axis p, -1<p ∧ p<0 ∧ representsParameter axis p s) ∧
      (∀ {axis Axis : Bool} {p P : ℝ} {s : PointRule}, p<0 → P<0 →
        representsParameter axis p s → representsParameter Axis P s → axis=Axis ∧ p=P) ∧
      (∀ {axis : Bool} {p : ℝ} {s v : PointRule},
        representsParameter axis p s → representsParameter axis p v → samePoints s v) := by
  obtain ⟨α,β,γ,ha,hb,hg,intervals⟩ := family_intervals
  refine ⟨α,β,γ,ha,hb,hg,?_,?_,fun hp hP a b => unique_parameter hp hP a b,
    fun a b => unique_point_rule a b⟩
  · intro axis p
    constructor
    · intro inside
      have lo : -1<p := by cases axis <;> simp at inside <;> linarith [hb.1]
      have hi : p<0 := by cases axis <;> simp at inside <;> linarith [ha.2.1,hg.2.1]
      have ok : admissible axis p := by
        cases axis with
        | true => exact (intervals p lo hi).1.mpr inside.2
        | false => exact (intervals p lo hi).2.mpr inside
      obtain ⟨s,r,rep,e,n,rows⟩ := realized_of_admissible axis p lo hi ok
      exact ⟨lo,hi,s,e,n,r,rep,rows⟩
    · rintro ⟨lo,hi,s,model⟩
      obtain ⟨r,ax,t,rep,tl,th,rows,ok⟩ := admissible_of_realized s model.1 model.2.1
      obtain ⟨rfl,rfl⟩ := unique_parameter hi th model
        (show representsParameter ax t s from ⟨model.1,model.2.1,r,rep,rows⟩)
      cases axis with
      | true => exact ⟨lo,(intervals p lo hi).1.mp ok⟩
      | false => exact (intervals p lo hi).2.mp ok
  · intro s e n
    obtain ⟨r,ax,p,rep,lo,hi,rows,_⟩ := admissible_of_realized s e n
    exact ⟨ax,p,lo,hi,e,n,r,rep,rows⟩

/-- The lower four nodes of every optimal two-axis rule are below 0.87%
of the total pyramid height. -/
theorem axis_height_bound {p : ℝ} (lo : -1<p) (hi : p<0) {s : PointRule}
    (model : representsParameter true p s) : height p < 87/10000 := by
  obtain ⟨α,β,γ,_,_,_,characterize,_,_,_⟩ := classify_positive_minimizers
  have lower := (characterize true p).mpr ⟨lo,hi,s,model⟩
  change -1<p ∧ p<α at lower
  let t : ℝ := -1163/1250
  have edge : α ≤ t := by
    by_contra! bad
    obtain ⟨_,_,v,vmodel⟩ := (characterize true t).mp ⟨by norm_num [t],bad⟩
    obtain ⟨r,ax,P,rep,pl,ph,rows,ok⟩ := admissible_of_realized v vmodel.1 vmodel.2.1
    obtain ⟨sym,par⟩ := unique_parameter (by norm_num [t] : t<0) ph vmodel
      (show representsParameter ax P v from ⟨vmodel.1,vmodel.2.1,r,rep,rows⟩)
    subst ax; subst P
    have invalid := (parameter_tests_iff true t pl ph).mp ok
    norm_num [window,t,axisPolynomial] at invalid
  unfold height
  dsimp [t] at edge
  linarith [lower.2]

end Pyramid
