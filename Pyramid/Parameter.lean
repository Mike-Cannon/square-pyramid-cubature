import Pyramid.Centreline
import Pyramid.Polynomial

namespace Pyramid.Parameter
noncomputable section
open Centreline

def q (p : ℝ) := (29*p-63)/(7*p-29)
def a (p : ℝ) := (116-28*q p)/(p*(p-q p))
def b (p : ℝ) := (116-28*p)/(q p*(q p-p))
def ell (p : ℝ) := 84-a p-b p
def B (axisPair : Bool) : ℝ := if axisPair then 8 else 20
def L (axisPair : Bool) : ℝ := if axisPair then 20 else 8
def fx (axisPair : Bool) (p : ℝ) := B axisPair*q p/(q p-p)
def fy (axisPair : Bool) (p : ℝ) := B axisPair*p/(p-q p)
def mass (u f : ℝ) := u^2/(315*f)
def height (t : ℝ) := (1+t)/8
def gap (axis : Bool) (t u f : ℝ) := (1-height t)^2 - (if axis then 2 else 1)*f/u
def horizontal (axis : Bool) (p : ℝ) : Prop :=
  0 < a p ∧ 0 < b p ∧ 0 < ell p ∧ 0 < gap axis p (a p) (fx axis p) ∧
  0 < gap axis (q p) (b p) (fy axis p) ∧ 0 < gap (!axis) 0 (ell p) (L axis)

def h (axis : Bool) (p : ℝ) (k : ℕ) :=
  8 / (((k:ℝ)+1)*(k+2)*(k+3)) -
    (mass (a p) (fx axis p)*(height p)^k +
     mass (b p) (fy axis p)*(height (q p))^k + mass (ell p) (L axis)*(height 0)^k)

def admissible (axis : Bool) (p : ℝ) : Prop :=
  horizontal axis p ∧ ∃ x y z u v w, completion (h axis p) x y z u v w

/-- Solving the positive-degree radial equations determines both repeated
radial masses and the second shifted height from the first. -/
theorem recover {p t A C E : ℝ} (hp : p < 0) (ht : 0 < t)
    (r0 : A+C+E=84) (r1 : A*p+C*t=28) (r2 : A*p^2+C*t^2=116)
    (r3 : A*p^3+C*t^3=252) : t=q p ∧ A=a p ∧ C=b p ∧ E=ell p := by
  have tq : t=q p := by
    apply (eq_div_iff (show 7*p-29 ≠ 0 by linarith)).mpr
    linear_combination -(r3 - (p+t)*r2 + p*t*r1)/4
  have ht' : p-t ≠ 0 := sub_ne_zero.mpr (hp.trans ht).ne
  have aa : A=a p := by
    unfold a; rw [← tq]
    apply (eq_div_iff (mul_ne_zero hp.ne ht')).mpr
    linear_combination r2-t*r1
  have bb : C=b p := by
    unfold b; rw [← tq]
    apply (eq_div_iff (mul_ne_zero ht.ne' (sub_ne_zero.mpr (hp.trans ht).ne'))).mpr
    linear_combination r2-p*r1
  exact ⟨tq,aa,bb,by unfold ell; linarith⟩

theorem parameter_unique {axis : Bool} {p x y z u v w X Y Z U V W : ℝ}
    (fst : completion (h axis p) x y z u v w)
    (snd : completion (h axis p) X Y Z U V W) :
    x=X ∧ y=Y ∧ z=Z ∧ u=U ∧ v=V ∧ w=W := completion_unique fst snd

end
end Pyramid.Parameter
