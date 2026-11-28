import Pyramid.Geometry
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

namespace Pyramid.Centreline
noncomputable section

def det3 (a b c d e : ℝ) := a*c*e + 2*b*c*d - a*d^2 - b^2*e - c^3

def minors (a b c d e : ℝ) : Prop := 0 < a ∧ 0 < a*c-b^2 ∧ 0 < det3 a b c d e

def form (a b c d e x y z : ℝ) :=
  a*x^2 + 2*b*x*y + 2*c*x*z + c*y^2 + 2*d*y*z + e*z^2

theorem form_pos {a b c d e x y z : ℝ} (h : minors a b c d e)
    (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < form a b c d e x y z := by
  obtain ⟨ha,hm,hd⟩ := h
  have pos : 0 < (a*c-b^2)*(a*x+b*y+c*z)^2 +
      ((a*c-b^2)*y+(a*d-b*c)*z)^2 + a*det3 a b c d e*z^2 := by
    by_cases hz : z = 0
    · subst z
      by_cases hy : y = 0
      · subst y
        simp at ne
        simpa using mul_pos hm (sq_pos_of_ne_zero (mul_ne_zero ha.ne' ne))
      · have hsq := sq_pos_of_ne_zero (mul_ne_zero hm.ne' hy)
        simp only [mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at *
        positivity
    · have hlast := mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hz)
      positivity
  have eq : a*(a*c-b^2)*form a b c d e x y z =
      (a*c-b^2)*(a*x+b*y+c*z)^2 + ((a*c-b^2)*y+(a*d-b*c)*z)^2 +
        a*det3 a b c d e*z^2 := by unfold form det3; ring
  exact pos_of_mul_pos_right (eq.symm ▸ pos) (mul_pos ha hm).le

def atoms (x y z u v w : ℝ) (k : ℕ) := u*x^k + v*y^k + w*z^k

def completion (h : ℕ → ℝ) (x y z u v w : ℝ) : Prop :=
  0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    ∀ k ≤ 5, atoms x y z u v w k = h k

private theorem atomic_minors {x y z u v w : ℝ}
    (xy : x < y) (yz : y < z) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let h := atoms x y z u v w
    minors (h 0) (h 1) (h 2) (h 3) (h 4) := by
  dsimp [minors, atoms]
  have xz := xy.trans yz
  have hxy := sq_pos_of_ne_zero (sub_ne_zero.mpr xy.ne)
  have hxz := sq_pos_of_ne_zero (sub_ne_zero.mpr xz.ne)
  have hyz := sq_pos_of_ne_zero (sub_ne_zero.mpr yz.ne)
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ = u*v*(x-y)^2 + u*w*(x-z)^2 + v*w*(y-z)^2 := by ring
      _ > 0 := by positivity
  · calc
      _ = u*v*w*(x-y)^2*(x-z)^2*(y-z)^2 := by unfold det3; ring
      _ > 0 := by positivity

def tests (h : ℕ → ℝ) : Prop :=
  minors (h 1) (h 2) (h 3) (h 4) (h 5) ∧
  minors (h 0-h 1) (h 1-h 2) (h 2-h 3) (h 3-h 4) (h 4-h 5)

theorem necessary {h : ℕ → ℝ} {x y z u v w : ℝ} (rep : completion h x y z u v w) :
    tests h := by
  obtain ⟨hx,xy,yz,hz,hu,hv,hw,hm⟩ := rep
  have a := atomic_minors xy yz (mul_pos hu hx) (mul_pos hv (hx.trans xy))
    (mul_pos hw ((hx.trans xy).trans yz))
  have b := atomic_minors xy yz (mul_pos hu (sub_pos.mpr ((xy.trans yz).trans hz)))
    (mul_pos hv (sub_pos.mpr (yz.trans hz))) (mul_pos hw (sub_pos.mpr hz))
  unfold tests
  rw [← hm 0 (by decide), ← hm 1 (by decide), ← hm 2 (by decide),
    ← hm 3 (by decide), ← hm 4 (by decide), ← hm 5 (by decide)]
  constructor
  · convert a using 1 <;> unfold atoms <;> ring_nf
  · convert b using 1 <;> unfold atoms <;> ring_nf

private def pencil (h : ℕ → ℝ) (k : ℕ) (t : ℝ) := h (k+1)-t*h k
def cubic (h : ℕ → ℝ) (t : ℝ) :=
  det3 (pencil h 0 t) (pencil h 1 t) (pencil h 2 t) (pencil h 3 t) (pencil h 4 t)

private def quad (h : ℕ → ℝ) (t : ℝ) :=
  pencil h 0 t * pencil h 2 t - (pencil h 1 t)^2

private theorem crossing {f : ℝ → ℝ} {l r : ℝ} (c : Continuous f) (lr : l < r)
    (sign : f l < 0 ∧ 0 < f r ∨ 0 < f l ∧ f r < 0) :
    ∃ x, l < x ∧ x < r ∧ f x = 0 := by
  rcases sign with ⟨hl,hr⟩|⟨hl,hr⟩
  · obtain ⟨x,mem,hx⟩ := intermediate_value_Icc lr.le c.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hr.le⟩)
    exact ⟨x,lt_of_le_of_ne mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne mem.2 (by rintro rfl; linarith),hx⟩
  · obtain ⟨x,mem,hx⟩ := intermediate_value_Icc' lr.le c.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hr.le,hl.le⟩)
    exact ⟨x,lt_of_le_of_ne mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne mem.2 (by rintro rfl; linarith),hx⟩

private theorem ordinary_form {h : ℕ → ℝ} (ok : tests h) {x y z : ℝ}
    (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < form (h 0) (h 1) (h 2) (h 3) (h 4) x y z := by
  have a := form_pos ok.1 hn
  have b := form_pos ok.2 hn
  unfold form at *
  linarith only [a,b]

private theorem ordinary_minors {h : ℕ → ℝ} (ok : tests h) :
    minors (h 0) (h 1) (h 2) (h 3) (h 4) := by
  have ha : 0 < h 0 := by linarith [ok.1.1, ok.2.1]
  have h2 := ordinary_form ok (x := -h 1) (y := h 0) (z := 0) (.inr (.inl ha.ne'))
  have hm : 0 < h 0*h 2 - (h 1)^2 := by
    apply pos_of_mul_pos_right (a := h 0) _ ha.le
    unfold form at h2
    linarith only [h2]
  have h3 := ordinary_form ok (x := h 1*h 3-(h 2)^2) (y := h 1*h 2-h 0*h 3)
    (z := h 0*h 2-(h 1)^2) (.inr (.inr hm.ne'))
  refine ⟨ha,hm,pos_of_mul_pos_right (a := h 0*h 2-(h 1)^2) ?_ hm.le⟩
  unfold form at h3
  unfold det3
  linarith only [h3]

/-- At a zero of the order-two pencil, the adjacent determinants have
opposite signs. Independence of the first two pencil columns gives strictness. -/
private theorem opposite {h : ℕ → ℝ} (ok : tests h) {t : ℝ}
    (hq : quad h t = 0) (hn : pencil h 0 t ≠ 0) :
    pencil h 0 t * cubic h t < 0 := by
  let A := pencil h 0 t
  let B := pencil h 1 t
  let C := pencil h 2 t
  let D := pencil h 3 t
  let E := pencil h 4 t
  change A*C-B^2=0 at hq
  have cross : A*D-B*C ≠ 0 := by
    intro bad
    have pos := ordinary_form ok (x := t*B) (y := -B-t*A) (z := A) (.inr (.inr hn))
    have r0 : h 0*(t*B)+h 1*(-B-t*A)+h 2*A=0 := by dsimp [A,B,pencil]; ring
    have r1 : h 1*(t*B)+h 2*(-B-t*A)+h 3*A=0 := by
      convert hq using 1; dsimp [A,B,C,pencil]; ring
    have r2 : h 2*(t*B)+h 3*(-B-t*A)+h 4*A=0 := by
      convert bad using 1; dsimp [A,B,C,D,pencil]; ring
    apply pos.ne'
    unfold form
    linear_combination (t*B)*r0 + (-B-t*A)*r1 + A*r2
  change A*det3 A B C D E < 0
  have ident : A*det3 A B C D E = -(A*D-B*C)^2 := by
    unfold det3; linear_combination (A*E-C^2)*hq
  rw [ident]; exact neg_neg_of_pos (sq_pos_of_ne_zero cross)

theorem cubic_roots {h : ℕ → ℝ} (ok : tests h) :
    ∃ x y z, 0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧
      cubic h x = 0 ∧ cubic h y = 0 ∧ cubic h z = 0 := by
  obtain ⟨h0,h2,_⟩ := ordinary_minors ok
  let m := h 1 / h 0
  have mpos : 0 < m := div_pos ok.1.1 h0
  have mlt : m < 1 := (div_lt_iff₀ h0).mpr (by linarith [ok.2.1])
  have lm : pencil h 0 m = 0 := by dsimp [pencil,m]; field_simp; ring
  have bm : pencil h 1 m ≠ 0 := by
    dsimp [pencil,m]; intro eq
    field_simp [h0.ne'] at eq; nlinarith
  have qm : quad h m < 0 := by simp [quad,lm,sq_pos_of_ne_zero bm]
  have q0 : 0 < quad h 0 := by simpa [quad,pencil] using ok.1.2.1
  have q1 : 0 < quad h 1 := by
    convert ok.2.2.1 using 1; simp [quad,pencil]; ring
  have qc : Continuous (quad h) := by unfold quad pencil; fun_prop
  obtain ⟨a,ha,am,qa⟩ := crossing qc mpos (.inr ⟨q0,qm⟩)
  obtain ⟨b,mb,hb,qb⟩ := crossing qc mlt (.inl ⟨qm,q1⟩)
  have la : 0 < pencil h 0 a := by
    change 0 < h 1-a*h 0
    linarith [(lt_div_iff₀ h0).mp am]
  have lb : pencil h 0 b < 0 := by
    change h 1-b*h 0 < 0
    linarith [(div_lt_iff₀ h0).mp mb]
  have ca := opposite ok qa la.ne'
  have cb := opposite ok qb lb.ne
  have ca' : cubic h a < 0 := neg_of_mul_neg_right ca la.le
  have cb' : 0 < cubic h b := pos_of_mul_neg_right cb lb.le
  have c0 : 0 < cubic h 0 := by simpa [cubic,pencil] using ok.1.2.2
  have c1 : cubic h 1 < 0 := by
    have hd := ok.2.2.2
    unfold cubic pencil det3 at *
    norm_num only [Nat.reduceAdd,one_mul]
    linarith only [hd]
  have cc : Continuous (cubic h) := by unfold cubic det3 pencil; fun_prop
  obtain ⟨x,hx,xa,cx⟩ := crossing cc ha (.inr ⟨c0,ca'⟩)
  obtain ⟨y,ay,yb,cy⟩ := crossing cc (am.trans mb) (.inl ⟨ca',cb'⟩)
  obtain ⟨z,bz,hz,cz⟩ := crossing cc hb (.inr ⟨cb',c1⟩)
  exact ⟨x,y,z,hx,xa.trans ay,yb.trans bz,hz,cx,cy,cz⟩

private def c0 (h : ℕ → ℝ) := det3 (h 1) (h 2) (h 3) (h 4) (h 5)
private def c1 (h : ℕ → ℝ) := -(h 0*h 3*h 5) + h 0*(h 4)^2 + h 1*h 2*h 5 -
  h 1*h 3*h 4 - (h 2)^2*h 4 + h 2*(h 3)^2
private def c2 (h : ℕ → ℝ) := h 0*h 2*h 5 - h 0*h 3*h 4 - (h 1)^2*h 5 +
  h 1*h 2*h 4 + h 1*(h 3)^2 - (h 2)^2*h 3
private def c3 (h : ℕ → ℝ) := -det3 (h 0) (h 1) (h 2) (h 3) (h 4)

private theorem cubic_expand (h : ℕ → ℝ) (x : ℝ) :
    cubic h x = c0 h + c1 h*x + c2 h*x^2 + c3 h*x^3 := by
  simp [cubic,pencil,c0,c1,c2,c3,det3]; ring

private theorem orthogonal (h : ℕ → ℝ) (k : ℕ) (hk : k ≤ 2) :
    c0 h*h k + c1 h*h (k+1) + c2 h*h (k+2) + c3 h*h (k+3) = 0 := by
  interval_cases k <;> simp [c0,c1,c2,c3,det3] <;> ring

private def weight (h : ℕ → ℝ) (x y z : ℝ) :=
  (h 2-(y+z)*h 1+y*z*h 0)/((x-y)*(x-z))

private theorem interpolate (h : ℕ → ℝ) {x y z : ℝ} (xy : x < y) (yz : y < z)
    {u v w : ℝ} (hx : cubic h x=0) (hy : cubic h y=0) (hz : cubic h z=0)
    (hu : u = weight h x y z) (hv : v = weight h y x z) (hw : w = weight h z x y)
    (ok : tests h) : ∀ k ≤ 5, atoms x y z u v w k = h k := by
  let W := atoms x y z u v w
  have base (k : ℕ) (hk : k ≤ 2) : W k = h k := by
    have xz := xy.trans yz
    interval_cases k <;> unfold W atoms <;> rw [hu,hv,hw] <;> unfold weight <;>
      field_simp [sub_ne_zero.mpr xy.ne,sub_ne_zero.mpr yz.ne,sub_ne_zero.mpr xz.ne,
        sub_ne_zero.mpr xy.ne',sub_ne_zero.mpr yz.ne',sub_ne_zero.mpr xz.ne'] <;> ring
  rw [cubic_expand] at hx hy hz
  have recur (k : ℕ) : c0 h*W k + c1 h*W (k+1) + c2 h*W (k+2) + c3 h*W (k+3)=0 := by
    unfold W atoms
    linear_combination u*x^k*hx + v*y^k*hy + w*z^k*hz
  have lead : c3 h ≠ 0 := neg_ne_zero.mpr (ordinary_minors ok).2.2.ne'
  have step (k : ℕ) (hk : k ≤ 2) (a : W k=h k) (b : W (k+1)=h (k+1))
      (c : W (k+2)=h (k+2)) : W (k+3)=h (k+3) := by
    apply mul_left_cancel₀ lead
    have eq := recur k
    rw [a,b,c] at eq
    linarith only [eq,orthogonal h k hk]
  have a := base 0 (by decide)
  have b := base 1 (by decide)
  have c := base 2 (by decide)
  have d := step 0 (by decide) a b c
  have e := step 1 (by decide) b c d
  have f := step 2 (by decide) c d e
  intro k hk
  interval_cases k <;> assumption

private theorem square_sum {h : ℕ → ℝ} {x y z u v w : ℝ}
    (hm : ∀ k ≤ 5, atoms x y z u v w k = h k) (l m n : ℝ) :
    form (h 0) (h 1) (h 2) (h 3) (h 4) l m n =
      u*(l+m*x+n*x^2)^2 + v*(l+m*y+n*y^2)^2 + w*(l+m*z+n*z^2)^2 := by
  rw [← hm 0 (by decide),← hm 1 (by decide),← hm 2 (by decide),← hm 3 (by decide),
    ← hm 4 (by decide)]
  unfold form atoms; ring

theorem completion_iff (h : ℕ → ℝ) :
    (∃ x y z u v w, completion h x y z u v w) ↔ tests h := by
  constructor
  · rintro ⟨x,y,z,u,v,w,rep⟩; exact necessary rep
  intro ok
  obtain ⟨x,y,z,hx,xy,yz,hz,cx,cy,cz⟩ := cubic_roots ok
  let u := weight h x y z
  let v := weight h y x z
  let w := weight h z x y
  have hm := interpolate h xy yz cx cy cz (u := u) (v := v) (w := w) rfl rfl rfl ok
  have positive (s t : ℝ) := ordinary_form ok (x := s*t) (y := -(s+t)) (z := 1)
    (Or.inr (Or.inr one_ne_zero))
  have isolate (s t j : ℝ) : s*t + -(s+t)*j + 1*j^2 = (j-s)*(j-t) := by ring
  have e (s t : ℝ) := (square_sum hm (s*t) (-(s+t)) 1) ▸ positive s t
  simp only [isolate] at e
  have eu := e y z
  have ev := e x z
  have ew := e x y
  simp at eu ev ew
  exact ⟨x,y,z,u,v,w,hx,xy,yz,hz,pos_of_mul_pos_left eu (sq_nonneg _),
    pos_of_mul_pos_left ev (sq_nonneg _),pos_of_mul_pos_left ew (sq_nonneg _),hm⟩

theorem completion_unique {h : ℕ → ℝ} {x y z u v w X Y Z U V W : ℝ}
    (first : completion h x y z u v w) (second : completion h X Y Z U V W) :
    x=X ∧ y=Y ∧ z=Z ∧ u=U ∧ v=V ∧ w=W := by
  obtain ⟨_,xy,yz,_,hu,hv,hw,hm⟩ := first
  obtain ⟨_,XY,YZ,_,_,_,_,hn⟩ := second
  let f (j : ℝ) := (j-X)*(j-Y)*(j-Z)
  have eq (k : ℕ) (hk : k ≤ 5) := (hm k hk).trans (hn k hk).symm
  have orth (k : ℕ) (hk : k ≤ 2) :
      u*x^k*f x + v*y^k*f y + w*z^k*f z = 0 := by
    have h0 := eq k (by omega)
    have h1 := eq (k+1) (by omega)
    have h2 := eq (k+2) (by omega)
    have h3 := eq (k+3) (by omega)
    unfold atoms at *
    unfold f
    linear_combination h3 - (X+Y+Z)*h2 + (X*Y+X*Z+Y*Z)*h1 - X*Y*Z*h0
  have e0 := orth 0 (by decide)
  have e1 := orth 1 (by decide)
  have e2 := orth 2 (by decide)
  norm_num only [pow_zero,pow_one,mul_one] at e0 e1
  have fx : f x=0 := by
    apply (mul_eq_zero.mp (show u*(x-y)*(x-z)*f x=0 by
      linear_combination e2 - (y+z)*e1 + y*z*e0)).resolve_left
    exact mul_ne_zero (mul_ne_zero hu.ne' (sub_ne_zero.mpr xy.ne)) (sub_ne_zero.mpr (xy.trans yz).ne)
  have fy : f y=0 := by
    apply (mul_eq_zero.mp (show v*(y-x)*(y-z)*f y=0 by
      linear_combination e2 - (x+z)*e1 + x*z*e0)).resolve_left
    exact mul_ne_zero (mul_ne_zero hv.ne' (sub_ne_zero.mpr xy.ne')) (sub_ne_zero.mpr yz.ne)
  have fz : f z=0 := by
    apply (mul_eq_zero.mp (show w*(z-x)*(z-y)*f z=0 by
      linear_combination e2 - (x+y)*e1 + x*y*e0)).resolve_left
    exact mul_ne_zero (mul_ne_zero hw.ne' (sub_ne_zero.mpr (xy.trans yz).ne')) (sub_ne_zero.mpr yz.ne')
  simp only [f,mul_eq_zero,sub_eq_zero] at fx fy fz
  obtain ⟨rfl,rfl,rfl⟩ : x=X ∧ y=Y ∧ z=Z := by
    rcases fx with (h|h)|h <;> rcases fy with (i|i)|i <;> rcases fz with (j|j)|j <;>
      first | exact ⟨h,i,j⟩ | exfalso; linarith
  have m0 := eq 0 (by decide)
  have m1 := eq 1 (by decide)
  have m2 := eq 2 (by decide)
  simp only [atoms,pow_zero,pow_one,mul_one] at m0 m1 m2
  have au : u=U := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x-y)*(x-z)*(u-U)=0 by
      linear_combination m2-(y+z)*m1+y*z*m0)).resolve_left
    exact mul_ne_zero (sub_ne_zero.mpr xy.ne) (sub_ne_zero.mpr (xy.trans yz).ne)
  have bv : v=V := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (y-z)*(v-V)=0 by
      rw [au] at m0 m1
      linear_combination m1-z*m0)).resolve_left
    exact sub_ne_zero.mpr yz.ne
  exact ⟨rfl,rfl,rfl,au,bv,by linarith⟩

end
end Pyramid.Centreline
