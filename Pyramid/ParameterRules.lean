import Pyramid.Parameter

namespace Pyramid.Parameter
noncomputable section
open Centreline

private theorem q_pos {p : ℝ} (hp : p < 0) : 0 < q p :=
  div_pos_of_neg_of_neg (by linarith) (by linarith)

private theorem q_lt {p : ℝ} (hp : p < 0) : q p < 7 := by
  apply (div_lt_iff_of_neg (by linarith : 7*p-29<0)).mpr
  linarith

private theorem sizes {p : ℝ} (hp : p < 0) (axis : Bool) :
    0 < fx axis p ∧ 0 < fy axis p ∧ 0 < L axis := by
  have hq := q_pos hp
  have Bpos : 0 < B axis := by cases axis <;> norm_num [B]
  refine ⟨div_pos (mul_pos Bpos hq) (by linarith),
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg Bpos hp) (by linarith),?_⟩
  cases axis <;> norm_num [L]

private theorem equations {p : ℝ} (hp : p < 0) (axis : Bool) :
    a p+b p+ell p=84 ∧ a p*p+b p*q p=28 ∧ a p*p^2+b p*(q p)^2=116 ∧
    a p*p^3+b p*(q p)^3=252 ∧ fx axis p + fy axis p=B axis ∧
    fx axis p*p+fy axis p*q p=0 := by
  have hq := q_pos hp
  have ne : p-q p ≠ 0 := sub_ne_zero.mpr (hp.trans hq).ne
  have ne' : q p-p ≠ 0 := sub_ne_zero.mpr (hp.trans hq).ne'
  have first : a p*p+b p*q p=28 := by unfold a b; field_simp [hp.ne,hq.ne',ne,ne']; ring
  have second : a p*p^2+b p*(q p)^2=116 := by unfold a b; field_simp [hp.ne,hq.ne',ne,ne']; ring
  have rel : q p*(7*p-29)=29*p-63 := by unfold q; field_simp (disch := linarith)
  refine ⟨by unfold ell; ring,first,second,?_,?_,?_⟩
  · linear_combination (p+q p)*second-p*q p*first-4*rel
  · unfold fx fy; field_simp [ne,ne']; ring
  · unfold fx fy; field_simp [ne,ne']; ring

def radiusSq (axis : Bool) (u f : ℝ) := (if axis then 2 else 1)*f/u

/-- Coordinate data of an orbit, stated without proof fields so matching
is independent of its construction. -/
def row (axis : Bool) (t u f : ℝ) (o : Orbit) : Prop :=
  o.z=height t ∧ o.mass=mass u f ∧ o.x^2=radiusSq axis u f ∧
    o.y=(if axis then 0 else o.x)

def rows (axis : Bool) (p : ℝ) (r : Rule) : Prop :=
  ∃ x y z, r.off.Perm [x,y,z] ∧ row axis p (a p) (fx axis p) x ∧
    row axis (q p) (b p) (fy axis p) y ∧ row (!axis) 0 (ell p) (L axis) z

private theorem make_row (axis : Bool) (t u f : ℝ) (ht : -1<t) (ht' : t<7)
    (hu : 0<u) (hf : 0<f) (room : 0<gap axis t u f) :
    ∃ o : Orbit, row axis t u f o ∧ 0<o.x := by
  have hd : 0 < radiusSq axis u f := by cases axis <;> simp [radiusSq] <;> positivity
  have hm : 0 < mass u f := by unfold mass; positivity
  let o := Witness15.four (!axis) (radiusSq axis u f) (height t) (mass u f) hd
    (by unfold height; linarith) (by unfold height; linarith)
    (by unfold gap at room; unfold radiusSq; linarith) hm
  refine ⟨o,⟨rfl,rfl,Real.sq_sqrt hd.le,?_⟩,Real.sqrt_pos.mpr hd⟩
  cases axis <;> rfl

private theorem row_values {axis : Bool} {t u f : ℝ} {o : Orbit}
    (r : row axis t u f o) (hu : 0<u) (hf : 0<f) :
    315*U o=u ∧ 315*D o=(if axis then 0 else f) ∧
    315*A o=(if axis then 4*f else 0) := by
  obtain ⟨_,hm,hx,hy⟩ := r
  cases axis <;> simp [radiusSq] at hx hy ⊢
  all_goals
    simp only [U,D,A,hm,hy,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
      sub_zero,add_zero,hx]
    simp [mass]; repeat' constructor <;> field_simp [hu.ne',hf.ne'] <;> ring

private theorem radial_raw {p q a b l : ℝ}
    (h0 : a+b+l=84) (h1 : a*p+b*q=28) (h2 : a*p^2+b*q^2=116) (h3 : a*p^3+b*q^3=252)
    (k : ℕ) (hk : k ≤ 3) :
    a/315*(height p)^k + b/315*(height q)^k + l/315*(height 0)^k = 4/3*beta 4 k := by
  interval_cases k <;> norm_num [height,beta,Nat.factorial] <;> linarith only [h0,h1,h2,h3]

private theorem angular_raw {p q a b l c : ℝ} (h0 : a+b+l=45*c)
    (h1 : a*p+b*q=0) (k : ℕ) (hk : k ≤ 1) :
    a/315*(height p)^k + b/315*(height q)^k + l/315*(height 0)^k = c*beta 6 k := by
  interval_cases k <;> norm_num [height,beta,Nat.factorial] <;> linarith only [h0,h1]

/-- Construct a strictly interior optimal point rule from any admissible parameter. -/
theorem realized_of_admissible (axis : Bool) (p : ℝ) (lo : -1<p) (hi : p<0)
    (ok : admissible axis p) :
    ∃ (s : PointRule) (r : Rule), Represents r s ∧ s.Exact ∧ s.support.card=15 ∧ rows axis p r := by
  obtain ⟨⟨ha,hb,hl,gx,gy,gz⟩,c,d,e,u,v,w,ct⟩ := ok
  obtain ⟨hc,cd,de,he,hu,hv,hw,mom⟩ := ct
  obtain ⟨hf,hg,hL⟩ := sizes hi axis
  have hq := q_pos hi
  obtain ⟨x,rx,xp⟩ := make_row axis p _ _ lo (by linarith) ha hf gx
  obtain ⟨y,ry,yp⟩ := make_row axis (q p) _ _ (by linarith) (q_lt hi) hb hg gy
  obtain ⟨z,rz,zp⟩ := make_row (!axis) 0 _ _ (by norm_num) (by norm_num) hl hL gz
  let ca := Witness15.center c u hc (by linarith) hu
  let cb := Witness15.center d v (by linarith) (by linarith) hv
  let cc := Witness15.center e w (by linarith) he hw
  have hzxy : x.z ≠ y.z := by rw [rx.1,ry.1]; unfold height; linarith
  have hzxz : x.z ≠ z.z := by rw [rx.1,rz.1]; unfold height; linarith
  have hzyz : y.z ≠ z.z := by rw [ry.1,rz.1]; unfold height; linarith
  let r : Rule := {
    centers := [ca,cb,cc], off := [x,y,z], onAxis := by simp [ca,cb,cc,Witness15.center]
    away := by simp [xp,yp,zp]
    distinct := by simp [ca,cb,cc,Witness15.center,cd.ne,de.ne,(cd.trans de).ne,
      xp.ne,yp.ne,zp.ne,hzxy,hzxz,hzyz] }
  obtain ⟨r0,r1,r2,r3,f0,f1⟩ := equations hi axis
  obtain ⟨ux,dx,ax⟩ := row_values rx ha hf
  obtain ⟨uy,dy,ay⟩ := row_values ry hb hg
  obtain ⟨uz,dz,az⟩ := row_values rz hl hL
  have normalize (j k : ℝ) (eq : 315*j=k) : j=k/315 := by linarith
  have exactness : DegreeFive r := by
    constructor
    · intro k hk
      have hm := mom k hk
      change u*c^k+(v*d^k+(w*e^k+(x.mass*x.z^k+(y.mass*y.z^k+(z.mass*z.z^k+0))))) = _
      rw [rx.1,ry.1,rz.1,rx.2.1,ry.2.1,rz.2.1]
      unfold atoms h at hm
      have moment : 8/(((k:ℝ)+1)*(k+2)*(k+3))=4*beta 2 k := by
        interval_cases k <;> norm_num [beta,Nat.factorial]
      linarith only [hm,moment]
    · intro k hk
      simpa [r,total,rx.1,ry.1,rz.1,normalize _ _ ux,normalize _ _ uy,normalize _ _ uz,add_assoc]
        using radial_raw r0 r1 r2 r3 k hk
    · intro k hk
      simp [r,total,rx.1,ry.1,rz.1,normalize _ _ dx,normalize _ _ dy,normalize _ _ dz,← add_assoc]
      cases axis <;> simp [B,L] at f0 f1 ⊢ <;> first
        | simpa using (angular_raw (p := p) (q := q p) (a := fx false p) (b := fy false p)
            (l := 0) (c := 4/9) (by linarith) (by assumption) k hk)
        | simpa using (angular_raw (p := p) (q := q p) (a := 0) (b := 0) (l := 20)
            (c := 4/9) (by norm_num) (by ring) k hk)
    · intro k hk
      simp [r,total,rx.1,ry.1,rz.1,normalize _ _ ax,normalize _ _ ay,normalize _ _ az,← add_assoc]
      cases axis <;> simp [B,L,show (4:ℝ)*8=32 by norm_num] at f0 f1 ⊢ <;> first
        | simpa using (angular_raw (p := p) (q := q p) (a := 4*fx true p) (b := 4*fy true p)
            (l := 0) (c := 32/45) (by linarith) (by linear_combination 4*f1) k hk)
        | simpa using (angular_raw (p := p) (q := q p) (a := 0) (b := 0) (l := 32)
            (c := 32/45) (by norm_num) (by ring) k hk)
  have four {axis : Bool} {j u f : ℝ} {o : Orbit} (hr : row axis j u f o) (ho : 0<o.x) :
      o.size=4 := by
    have y := hr.2.2.2
    unfold Orbit.size
    rw [if_neg ho.ne',if_pos]
    cases axis with
    | true => exact Or.inl y
    | false => exact Or.inr y.symm
  have n : r.nodes=15 := by simp [r,Rule.nodes,count,four rx xp,four ry yp,four rz zp]
  obtain ⟨s,rep⟩ := r.realize
  exact ⟨s,r,rep,rep.exact_iff.mpr exactness,rep.card.trans n,x,y,z,.refl _,rx,ry,rz⟩

private theorem centers_sorted (r : Rule) (len : r.centers.length=3) :
    ∃ c d e, r.centers.Perm [c,d,e] ∧ c.z<d.z ∧ d.z<e.z := by
  obtain ⟨c,d,e,ls⟩ : ∃ c d e, r.centers=[c,d,e] := by
    generalize hs : r.centers = s at len ⊢
    rcases s with _|⟨c,s⟩
    · simp at len
    rcases s with _|⟨d,s⟩
    · simp at len
    rcases s with _|⟨e,s⟩
    · simp at len
    simp only [List.length_cons] at len
    exact ⟨_,_,_,by rw [List.length_eq_zero_iff.mp (by omega : s.length=0)]⟩
  have axis0 (o : Orbit) (inC : o ∈ [c,d,e]) : o.x=0 ∧ o.y=0 := by
    have x0 := r.onAxis o (ls ▸ inC)
    exact ⟨x0,le_antisymm (x0 ▸ o.hxy) o.hy⟩
  have cc := axis0 c (by simp)
  have dd := axis0 d (by simp)
  have ee := axis0 e (by simp)
  have nd := (List.nodup_append.mp (List.map_append .. ▸ r.distinct)).1
  rw [ls] at nd ⊢
  simp [cc.1,cc.2,dd.1,dd.2,ee.1,ee.2] at nd
  have rev (a b c : Orbit) : [a,b,c].Perm [c,b,a] := (List.reverse_perm _).symm
  have swap (a b c : Orbit) : [a,b,c].Perm [b,a,c] := List.Perm.swap _ _ _
  have mid (a b c : Orbit) : [a,b,c].Perm [a,c,b] := (List.Perm.swap _ _ []).cons _
  rcases lt_or_gt_of_ne nd.1.1 with h|h <;> rcases lt_or_gt_of_ne nd.1.2 with i|i <;>
    rcases lt_or_gt_of_ne nd.2 with j|j
  all_goals first
    | exact ⟨c,d,e,.refl _,h,j⟩
    | exact ⟨c,e,d,mid ..,i,j⟩
    | exact ⟨d,c,e,swap ..,h,i⟩
    | exact ⟨d,e,c,(swap ..).trans (mid ..),j,i⟩
    | exact ⟨e,c,d,(mid ..).trans (swap ..),i,h⟩
    | exact ⟨e,d,c,rev ..,j,h⟩

private theorem positive_radial (o : Orbit) (away : 0<o.x) :
    0<315*U o ∧ 0<W o := by
  have hm : 0<o.mass := o.positive
  unfold U W; constructor <;> positivity

private theorem extract_row {axis : Bool} {o : Orbit} {t' u f : ℝ}
    (heightEq : t o=t') (rad : 315*U o=u) (fourth : W o=f)
    (shape : o.y = if axis then 0 else o.x) (away : 0<o.x) :
    row axis t' u f o ∧ 0<gap axis t' u f := by
  have pos := positive_radial o away
  have u0 : u ≠ 0 := (rad ▸ pos.1).ne'
  have f0 : f ≠ 0 := (fourth ▸ pos.2).ne'
  have zEq : o.z=height t' := by unfold t at heightEq; unfold height; linarith
  have mEq : o.mass=mass u f := by
    unfold mass
    apply (eq_div_iff (mul_ne_zero (by norm_num) f0)).mpr
    rw [← rad,← fourth]; unfold W U; ring
  have xEq : o.x^2=radiusSq axis u f := by
    unfold radiusSq; apply (eq_div_iff u0).mpr
    rw [← rad,← fourth]
    unfold W U
    cases axis <;> simp [shape] <;> ring
  refine ⟨⟨zEq,mEq,xEq,shape⟩,?_⟩
  have interior : o.x<1-o.z := o.interior
  change 0<(1-height t')^2-radiusSq axis u f
  rw [← zEq,← xEq]
  nlinarith [mul_pos (sub_pos.mpr interior) (show 0 < 1-o.z+o.x by linarith)]

private theorem center_data {r : Rule} (he : DegreeFive r) (n : r.nodes=15)
    {ax : Bool} {p : ℝ} (recon : rows ax p r) :
    ∃ c d e, r.centers.Perm [c,d,e] ∧ completion (h ax p) c.z d.z e.z c.mass d.mass e.mass := by
  obtain ⟨x,y,z,op,rx,ry,rz⟩ := recon
  have count := (orbit_reduction_fifteen r he n.le).1
  obtain ⟨c,d,e,cp,cd,de⟩ := centers_sorted r (by omega)
  refine ⟨c,d,e,cp,?_⟩
  have ez : e.z < 1 := by have hi : e.x < 1-e.z := e.interior; linarith [e.hy.trans e.hxy]
  refine ⟨c.hz,cd,de,ez,c.positive,d.positive,e.positive,?_⟩
  intro k hk
  have H := he.height k hk
  unfold total at H
  rw [List.map_append,List.sum_append,(cp.map _).sum_eq,(op.map _).sum_eq] at H
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at H
  have vol : 4*beta 2 k=8/(((k:ℝ)+1)*(k+2)*(k+3)) := by
    interval_cases k <;> norm_num [beta,Nat.factorial]
  rw [rx.1,ry.1,rz.1,rx.2.1,ry.2.1,rz.2.1,vol] at H
  unfold atoms h
  linarith only [H]

/-- Every optimal positive interior point rule has the canonical reconstructed data.
The parameter is the shifted height of the lower repeated orbit. -/
theorem admissible_of_realized (s : PointRule) (exactness : s.Exact) (nodes : s.support.card=15) :
    ∃ (r : Rule) (axis : Bool) (p : ℝ), Represents r s ∧ -1<p ∧ p<0 ∧
      rows axis p r ∧ admissible axis p := by
  obtain ⟨r,rep⟩ := s.compress
  have he := rep.exact_iff.mp exactness
  have n : r.nodes=15 := rep.card.symm.trans nodes
  obtain ⟨i,j,k,perm,shape⟩ := ordered_orbits r he n.le
  obtain ⟨x,y,z,op,shape,ordered⟩ :
      ∃ x y z, r.off.Perm [x,y,z] ∧
        ((Pyramid.axis x ∧ Pyramid.axis y ∧ diag z) ∨ (diag x ∧ diag y ∧ Pyramid.axis z)) ∧
        t x ≤ t y := by
    rcases le_total (t i) (t j) with h|h
    · exact ⟨i,j,k,perm,shape,h⟩
    · refine ⟨j,i,k,perm.trans (List.Perm.swap _ _ _),?_,h⟩
      exact shape.imp (fun ⟨a,b,c⟩ => ⟨b,a,c⟩) (fun ⟨a,b,c⟩ => ⟨b,a,c⟩)
  obtain ⟨tz,pattern,quart,r0,r1,r2,r3⟩ := arrangement_data r he x y z op shape
  have away (o : Orbit) (ho : o ∈ [x,y,z]) := r.away o (op.mem_iff.mpr ho)
  have xx := away x (by simp)
  have yy := away y (by simp)
  have zz := away z (by simp)
  obtain ⟨px,wx⟩ := positive_radial x xx
  obtain ⟨py,wy⟩ := positive_radial y yy
  obtain ⟨pz,wz⟩ := positive_radial z zz
  have nonzero : t x ≠ 0 := by
    intro zero; rw [zero] at quart r1
    have hy : t y=0 := by simpa [wy.ne'] using quart
    simp [hy] at r1
  have hp : t x<0 := by
    by_contra! le
    have pos := lt_of_le_of_ne le nonzero.symm
    linarith [mul_pos wx pos,mul_pos wy (pos.trans_le ordered)]
  have hq : 0<t y := by
    by_contra! neg
    linarith [mul_neg_of_pos_of_neg wx hp,mul_nonpos_of_nonneg_of_nonpos wy.le neg]
  obtain ⟨tq,ra,rb,rl⟩ := recover hp hq r0 r1 r2 r3
  have lo : -1<t x := by have hz : 0<x.z := x.hz; unfold t; linarith
  obtain ⟨ax,sx,sy,sz,sum,single⟩ :
      ∃ ax : Bool, x.y=(if ax then 0 else x.x) ∧ y.y=(if ax then 0 else y.x) ∧
      z.y=(if !ax then 0 else z.x) ∧ W x+W y=B ax ∧ W z=L ax := by
    rcases shape with ⟨xi,yi,zi⟩|⟨xi,yi,zi⟩ <;>
      rcases pattern with ⟨xa,S,T⟩|⟨xd,S,T⟩
    · exact ⟨true,xi,yi,zi.symm,S,T⟩
    · unfold Pyramid.axis at xi; unfold diag at xd; linarith
    · unfold Pyramid.axis at xa; unfold diag at xi; linarith
    · exact ⟨false,xi.symm,yi.symm,zi,S,T⟩
  have fq : W x=fx ax (t x) := by
    unfold fx; rw [← tq]
    apply (eq_div_iff (sub_ne_zero.mpr (hp.trans hq).ne')).mpr
    linear_combination t y*sum-quart
  have gq : W y=fy ax (t x) := by
    unfold fy; rw [← tq]
    apply (eq_div_iff (sub_ne_zero.mpr (hp.trans hq).ne)).mpr
    linear_combination t x*sum-quart
  obtain ⟨rx,gx⟩ := extract_row rfl ra fq sx xx
  obtain ⟨ry,gy⟩ := extract_row tq rb gq sy yy
  obtain ⟨rz,gz⟩ := extract_row tz rl single sz zz
  have recon : rows ax (t x) r := ⟨x,y,z,op,rx,ry,rz⟩
  obtain ⟨c,d,e,_,centers⟩ := center_data he n recon
  exact ⟨r,ax,t x,rep,lo,hp,recon,⟨ra ▸ px,rb ▸ py,rl ▸ pz,gx,gy,gz⟩,
    c.z,d.z,e.z,c.mass,d.mass,e.mass,centers⟩

private theorem orbit_eq {o v : Orbit} (x : o.x=v.x) (y : o.y=v.y)
    (z : o.z=v.z) (m : o.mass=v.mass) : o=v := by
  cases o; cases v; congr

private theorem row_unique {axis : Bool} {t u f : ℝ} {o v : Orbit}
    (a : row axis t u f o) (b : row axis t u f v) : o=v := by
  have sq := a.2.2.1.trans b.2.2.1.symm
  have ox := o.hy.trans o.hxy
  have vx := v.hy.trans v.hxy
  have x : o.x=v.x := by nlinarith [sq_nonneg (o.x-v.x)]
  exact orbit_eq x (by rw [a.2.2.2,b.2.2.2,x]) (a.1.trans b.1.symm)
    (a.2.1.trans b.2.1.symm)

/-- Point rules are identified by their support and their weights on it.
Values of the weight function outside the finite support never enter the sum. -/
def samePoints (s v : PointRule) : Prop :=
  s.support=v.support ∧ ∀ q ∈ s.support, s.weight q=v.weight q

def representsParameter (axis : Bool) (p : ℝ) (s : PointRule) : Prop :=
  s.Exact ∧ s.support.card=15 ∧ ∃ r : Rule, Represents r s ∧ rows axis p r

theorem unique_point_rule {axis : Bool} {p : ℝ} {s v : PointRule}
    (a : representsParameter axis p s) (b : representsParameter axis p v) :
    samePoints s v := by
  obtain ⟨ae,an,r,rep,ar⟩ := a
  obtain ⟨be,bn,R,REP,br⟩ := b
  obtain ⟨c,d,e,cp,ac⟩ := center_data (rep.exact_iff.mp ae) (rep.card.symm.trans an) ar
  obtain ⟨C,D,E,CP,bc⟩ := center_data (REP.exact_iff.mp be) (REP.card.symm.trans bn) br
  obtain ⟨cz,dz,ez,cm,dm,em⟩ := completion_unique ac bc
  have centerEq {r R : Rule} {o v : Orbit} (mem : o ∈ r.centers) (MEM : v ∈ R.centers)
      (z : o.z=v.z) (mass : o.mass=v.mass) : o=v := by
    have l := r.onAxis o mem
    have h := R.onAxis v MEM
    exact orbit_eq (l.trans h.symm) (by linarith [o.hy,o.hxy,v.hy,v.hxy]) z mass
  have cc := centerEq (cp.mem_iff.mpr (show c ∈ [c,d,e] by simp))
    (CP.mem_iff.mpr (show C ∈ [C,D,E] by simp)) cz cm
  have dd := centerEq (cp.mem_iff.mpr (show d ∈ [c,d,e] by simp))
    (CP.mem_iff.mpr (show D ∈ [C,D,E] by simp)) dz dm
  have ee := centerEq (cp.mem_iff.mpr (show e ∈ [c,d,e] by simp))
    (CP.mem_iff.mpr (show E ∈ [C,D,E] by simp)) ez em
  obtain ⟨x,y,z,op,rx,ry,rz⟩ := ar
  obtain ⟨X,Y,Z,OP,RX,RY,RZ⟩ := br
  rw [cc,dd,ee] at cp
  rw [row_unique rx RX,row_unique ry RY,row_unique rz RZ] at op
  have perm := (cp.trans CP.symm).append (op.trans OP.symm)
  have blocks : r.blocks=R.blocks := by
    ext o; simpa [Rule.blocks] using (perm.mem_iff (a := o))
  refine ⟨by rw [rep.support,REP.support,blocks],?_⟩
  intro q hq
  rw [rep.support] at hq
  obtain ⟨o,ho,orb⟩ := Finset.mem_biUnion.mp hq
  exact (rep.weights o ho q orb).trans (REP.weights o (blocks ▸ ho) q orb).symm

private theorem recognize {axis : Bool} {p : ℝ} (hp : p<0) {s : PointRule}
    (repP : representsParameter axis p s) :
    ∃ l : Point, l ∈ s.support ∧ canonical l=l ∧ 0<l.1 ∧ l.2.2=height p ∧
      l.2.1=(if axis then 0 else l.1) ∧
      ∀ v ∈ s.support, 0<(canonical v).1 →
        height p ≤ v.2.2 ∧ (v.2.2=height p → canonical v=l) := by
  obtain ⟨_,_,r,rep,x,y,z,op,rx,ry,rz⟩ := repP
  have off := op.mem_iff.mpr (show x ∈ [x,y,z] by simp)
  have xb : x ∈ r.blocks := by simp [Rule.blocks,off]
  have xp := r.away x off
  refine ⟨x.pos,?_,x.canonical_pos,xp,rx.1,rx.2.2.2,?_⟩
  · rw [rep.support]
    exact Finset.mem_biUnion.mpr ⟨x,xb,(mem_images_iff x _).mpr x.canonical_pos⟩
  intro v hv hvx
  rw [rep.support] at hv
  obtain ⟨o,ho,mem⟩ := Finset.mem_biUnion.mp hv
  have eq := (mem_images_iff o v).mp mem
  have eqZ := congrArg (fun v : Point => v.2.2) eq
  change v.2.2=o.z at eqZ
  have ox : 0<o.x := by change 0 < o.pos.1; rwa [eq] at hvx
  have loc : o ∈ r.centers ∨ o ∈ r.off := by simpa [Rule.blocks] using ho
  rcases loc with c|f
  · exact (ox.ne' (r.onAxis o c)).elim
  rcases List.mem_cons.mp (op.mem_iff.mp f) with rfl|tail
  · exact ⟨(eqZ.trans rx.1).ge,fun _ => eq⟩
  rcases List.mem_cons.mp tail with rfl|tail
  · rw [eqZ,ry.1]
    have lt : height p < height (q p) := by unfold height; linarith [q_pos hp]
    exact ⟨lt.le,fun h => (lt.ne' h).elim⟩
  have oz := List.mem_singleton.mp tail
  subst o
  rw [eqZ,rz.1]
  have lt : height p < height 0 := by unfold height; linarith
  exact ⟨lt.le,fun h => (lt.ne' h).elim⟩

theorem unique_parameter {axis Axis : Bool} {p P : ℝ} (hp : p<0) (hP : P<0)
    {s : PointRule} (a : representsParameter axis p s) (b : representsParameter Axis P s) :
    axis=Axis ∧ p=P := by
  obtain ⟨l,lmem,lc,lx,lz,ly,first⟩ := recognize hp a
  obtain ⟨L,Lmem,Lc,Lx,Lz,Ly,second⟩ := recognize hP b
  obtain ⟨low,_⟩ := first L Lmem (by rwa [Lc])
  obtain ⟨high,same⟩ := second l lmem (by rwa [lc])
  rw [lz] at high
  rw [Lz] at low
  have par : p=P := by unfold height at low high; linarith
  subst P
  have lL := lc.symm.trans (same lz)
  subst L
  refine ⟨?_,rfl⟩
  cases axis <;> cases Axis <;> simp_all

end
end Pyramid.Parameter
