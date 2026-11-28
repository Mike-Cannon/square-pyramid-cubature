import Pyramid.Geometry

namespace Pyramid.Exclusion
noncomputable section
def hankel (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  c j*c (j+2)*c (j+4) + 2*c (j+1)*c (j+2)*c (j+3) -
  c j*c (j+3)^2 - c (j+4)*c (j+1)^2 - c (j+2)^3

/-- Scaled full height moments, for t = 8z-1 and mass multiplied by 315. -/
def H : ℕ → ℝ
  | 0 => 420 | 1 => 420 | 2 => 1428 | 3 => 4788 | 4 => 19332 | _ => 84420

private def M (s v : ℝ) : ℕ → ℝ
  | 0 => (28*s-116)^2-v*28^2
  | 1 => v*((28*s-116)*28-28*116)
  | n+2 => s*M s v (n+1)-v*M s v n

private def C (s v B L : ℝ) (k : ℕ) :=
  v^2*B*L*H k - L*M s v k - (if k = 0 then B*(84*v-(28*s-116))^2 else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem incompatible (s v B L : ℝ) (hv : v ≠ 0) (rel : 7*v=29*s-63)
    (hm : 84*v ≠ 28*s-116)
    (shape : (B=8 ∧ L=20) ∨ (B=20 ∧ L=8))
    (h0 : hankel (C s v B L) 0 = 0) (h1 : hankel (C s v B L) 1 = 0) : False := by
  have vr : v = (29*s-63)/7 := by linarith
  have nz : 29*s-63 ≠ 0 := by intro h; apply hv; linarith
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have ident : hankel (C s v 8 20) 1 =
        -4831838208000*(29*s-63)^4*(671*s-1162)^2/16807 := by
      rw [vr]; norm_num [hankel,C,H,M]; ring
    rw [ident] at h1
    rcases (by simpa [nz] using h1 : 671*s-1162 = 0) with he
    have sr : s = 1162/671 := by linarith
    rw [vr,sr] at h0
    norm_num [hankel,C,H,M] at h0
  · have ident : hankel (C s v 20 8) 1 =
        -135291469824000*(s-2)^2*(29*s-63)^4 := by
      rw [vr]; norm_num [hankel,C,H,M]; ring
    rw [ident] at h1
    have he : s-2=0 := by simpa [nz] using h1
    apply hm
    linarith

/-- The two centre moments matrices have rank at most two. For either
assignment of quartic weights this contradicts the off-centre moments. -/
theorem impossible (p q a b l bp bq B L m n o : ℝ) (c : ℕ → ℝ)
    (hl : l ≠ 0) (hbp : bp ≠ 0) (hbq : bq ≠ 0)
    (shape : (B=8 ∧ L=20) ∨ (B=20 ∧ L=8))
    (quart : bp+bq=B) (quart1 : bp*p+bq*q=0)
    (massP : bp*m=a^2) (massQ : bq*n=b^2) (massL : L*o=l^2)
    (r0 : a+b+l=84) (r1 : a*p+b*q=28) (r2 : a*p^2+b*q^2=116)
    (r3 : a*p^3+b*q^3=252)
    (mom : ∀ k ≤ 5, c k + m*p^k+n*q^k+o*(0:ℝ)^k=H k)
    (det0 : hankel c 0=0) (det1 : hankel c 1=0) : False := by
  let s := p+q
  let v := p*q
  have rel : 7*v=29*s-63 := by
    dsimp [s,v]
    linear_combination -(r3 - (p+q)*r2 + p*q*r1)/4
  have hv : v ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with hp|hq
    · rw [hp] at quart1 r1
      have : q=0 := by simpa [hbq] using quart1
      simp [this] at r1
    · rw [hq] at quart1 r1
      have : p=0 := by simpa [hbp] using quart1
      simp [this] at r1
  have us : v*(a+b)=28*s-116 := by
    dsimp [s,v]; linear_combination (p+q)*r1 - r2
  have ul : v*l=84*v-(28*s-116) := by linear_combination v*r0-us
  have hm : 84*v ≠ 28*s-116 := by
    intro h
    exact (mul_ne_zero hv hl) (by linarith)
  have wp : v*B=bp*p*(q-p) := by
    dsimp [v]; linear_combination p*quart1 - p*q*quart
  have wq : v*B=bq*q*(p-q) := by
    dsimp [v]; linear_combination q*quart1 - p*q*quart
  have ap : 28*s-116-28*p=a*p*(q-p) := by
    dsimp [s]; linear_combination r2-q*r1
  have aq : 28*s-116-28*q=b*q*(p-q) := by
    dsimp [s]; linear_combination r2-p*r1
  have mp : (v*B)*m = (28*s-116-28*p)*a := by
    rw [wp,ap]; linear_combination p*(q-p)*massP
  have mq : (v*B)*n = (28*s-116-28*q)*b := by
    rw [wq,aq]; linear_combination q*(p-q)*massQ
  have mm (k : ℕ) : v^2*B*(m*p^k+n*q^k)=M s v k := by
    induction k using Nat.twoStepInduction with
    | zero =>
      simp only [pow_zero,mul_one,M]
      linear_combination v*mp+v*mq+(28*s-116)*us-28*v*r1
    | one =>
      simp only [pow_one,M]
      linear_combination v*p*mp+v*q*mq+v*(28*s-116)*r1-28*v*r2
    | more k ih ih' =>
      rw [M,← ih,← ih']
      dsimp [s,v]
      ring
  have om : v^2*L*o = (84*v-(28*s-116))^2 := by
    rw [← ul]; linear_combination v^2*massL
  let scale := v^2*B*L
  have cm (k : ℕ) (hk : k ≤ 5) : C s v B L k = scale*c k := by
    unfold C scale
    rw [← mm]
    by_cases h : k=0
    · subst k; simp [← om]
      have hh := mom 0 (by decide)
      simp only [pow_zero,mul_one] at hh
      linear_combination -(v^2*B*L)*hh
    · have hh := mom k hk
      simp [h] at hh ⊢
      linear_combination -(v^2*B*L)*hh
  apply incompatible s v B L hv rel hm shape
  all_goals
    unfold hankel at *
    norm_num only [Nat.reduceAdd] at *
    simp only [cm 0 (by decide), cm 1 (by decide), cm 2 (by decide), cm 3 (by decide),
      cm 4 (by decide), cm 5 (by decide)]
  · linear_combination scale^3*det0
  · linear_combination scale^3*det1

end
end Pyramid.Exclusion
