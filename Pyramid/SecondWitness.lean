import Pyramid.Witness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

namespace Pyramid
noncomputable section
namespace SecondWitness
open Witness15 (center four)

/-- Integer polynomial orthogonal to 1,z,z² for the remaining centreline moments. -/
def cubic (z : ℝ) := 27674700432569025421952*z^3 - 28311371552588694420416*z^2 + 5845700899710332330926*z - 132277407956029041937

private theorem roots : ∃ a b c : ℝ,
    a ∈ Set.Icc (25/1000) (26/1000) ∧ b ∈ Set.Icc (247/1000) (248/1000) ∧
    c ∈ Set.Icc (749/1000) (750/1000) ∧ cubic a = 0 ∧ cubic b = 0 ∧ cubic c = 0 := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  have up (l h : ℝ) (ordered : l ≤ h) (lo : cubic l ≤ 0) (hi : 0 ≤ cubic h) :=
    intermediate_value_Icc ordered cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  have down (l h : ℝ) (ordered : l ≤ h) (lo : 0 ≤ cubic l) (hi : cubic h ≤ 0) :=
    intermediate_value_Icc' ordered cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hi,lo⟩)
  obtain ⟨a,ha,ea⟩ := up (25/1000) (26/1000) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨b,hb,eb⟩ := down (247/1000) (248/1000) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨c,hc,ec⟩ := up (749/1000) (750/1000) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  exact ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩

/-- Moments of the volume remaining after subtracting the three off-centre orbits. -/
def residual : ℕ → ℝ
  | 0 => 4541206523773/11380686408090
  | 1 => 286511500179/2529041424020
  | 2 => 3512700495523/63731843885304
  | 3 => 10949856190807/318659219426520
  | 4 => 389302425199/16185865113728
  | _ => 718302175902037/40788380086594560

/-- Weight obtained by integrating the quadratic Lagrange basis polynomial. -/
def weight (a b c : ℝ) :=
  (residual 2 - (b+c)*residual 1 + b*c*residual 0) / ((a-b)*(a-c))

private theorem center_moments {a b c : ℝ} (ab : a < b) (bc : b < c)
    (ha : cubic a = 0) (hb : cubic b = 0) (hc : cubic c = 0) (k : ℕ) (hk : k ≤ 5) :
    weight a b c*a^k + weight b a c*b^k + weight c a b*c^k = residual k := by
  let W (j : ℕ) := weight a b c*a^j + weight b a c*b^j + weight c a b*c^j
  have base (j : ℕ) (hj : j ≤ 2) : W j = residual j := by
    have ac := ab.trans bc
    interval_cases j <;> unfold W weight <;>
      field_simp [sub_ne_zero.mpr ab.ne,sub_ne_zero.mpr bc.ne,sub_ne_zero.mpr ac.ne,
        sub_ne_zero.mpr ab.ne',sub_ne_zero.mpr bc.ne',sub_ne_zero.mpr ac.ne'] <;> ring
  have recur (j : ℕ) : 27674700432569025421952*W (j+3) - 28311371552588694420416*W (j+2) + 5845700899710332330926*W (j+1) - 132277407956029041937*W j = 0 := by
    unfold W; unfold cubic at ha hb hc
    linear_combination weight a b c*a^j*ha + weight b a c*b^j*hb + weight c a b*c^j*hc
  change W k = residual k
  have h0 := base 0 (by decide)
  have h1 := base 1 (by decide)
  have h2 := base 2 (by decide)
  have r0 := recur 0
  have r1 := recur 1
  have r2 := recur 2
  norm_num [residual] at h0 h1 h2 r0 r1 r2
  interval_cases k <;> norm_num [residual] <;> linarith

private theorem positive_weights {a b c : ℝ}
    (ha : a ∈ Set.Icc (25/1000) (26/1000)) (hb : b ∈ Set.Icc (247/1000) (248/1000))
    (hc : c ∈ Set.Icc (749/1000) (750/1000)) :
    0 < weight a b c ∧ 0 < weight b a c ∧ 0 < weight c a b := by
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  obtain ⟨cl,cu⟩ := hc
  have ab : a < b := by linarith
  have bc : b < c := by linarith
  have ac := ab.trans bc
  unfold weight
  norm_num only [residual]
  refine ⟨div_pos ?_ (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (sub_neg.mpr ac)),
    div_pos_of_neg_of_neg ?_ (mul_neg_of_pos_of_neg (sub_pos.mpr ab) (sub_neg.mpr bc)),
    div_pos ?_ (mul_pos (sub_pos.mpr ac) (sub_pos.mpr bc))⟩
  · have h := mul_le_mul bl cl (by norm_num) (by linarith : 0 ≤ b)
    linarith
  · have h := mul_le_mul au cu (by linarith : 0 ≤ c) (by norm_num)
    linarith
  · have h : 0 ≤ a*b := mul_nonneg (by linarith) (by linarith)
    linarith

private def low := four false (355601/390625) (1/1000) (122070312500000/1382731968644271)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private def high := four false (5689616/20187049) (3991/8986) (1830973644346505693/5116554326554333110)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private def singleDiagonal := four true (355601/986028) (1/8) (432111651904/885164498407)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- An explicit algebraic certificate of existence. -/
theorem exists_rule : ∃ r : Rule, DegreeFive r ∧ r.nodes = 15 ∧
    ∃ a b d, r.off = [a,b,d] ∧ a.y = 0 ∧ b.y = 0 ∧ d.y = d.x := by
  obtain ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩ := roots
  obtain ⟨wa,wb,wc⟩ := positive_weights ha hb hc
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  obtain ⟨cl,cu⟩ := hc
  have ab : a < b := by linarith
  have bc : b < c := by linarith
  have ac := ab.trans bc
  let ca := center a (weight a b c) (by linarith) (by linarith) wa
  let cb := center b (weight b a c) (by linarith) (by linarith) wb
  let cc := center c (weight c a b) (by linarith) (by linarith) wc
  have lp : 0 < low.x := Real.sqrt_pos.2 (by norm_num)
  have hp : 0 < high.x := Real.sqrt_pos.2 (by norm_num)
  have sp : 0 < singleDiagonal.x := Real.sqrt_pos.2 (by norm_num)
  let r : Rule := {
    centers := [ca, cb, cc]
    off := [low, high, singleDiagonal]
    onAxis := by simp [ca,cb,cc,center]
    away := by simp [lp,hp,sp]
    distinct := by
      have lh : low.z ≠ high.z := by norm_num [low,high,four]
      have ls : low.z ≠ singleDiagonal.z := by norm_num [low,singleDiagonal,four]
      have hs : high.z ≠ singleDiagonal.z := by norm_num [high,singleDiagonal,four]
      simp [ca,cb,cc,center,ab.ne,bc.ne,ac.ne,lp.ne,hp.ne,sp.ne,lh,ls,hs]
  }
  have squares : low.x^2 = 355601/390625 ∧ high.x^2 = 5689616/20187049 ∧ singleDiagonal.x^2 = 355601/986028 :=
    ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have ly : low.y = 0 := rfl
  have hy : high.y = 0 := rfl
  have sy : singleDiagonal.y = singleDiagonal.x := rfl
  refine ⟨r, ?_, ?_, low, high, singleDiagonal, rfl, ly, hy, sy⟩
  · constructor
    · intro k hk
      have hm := center_moments ab bc ea eb ec k hk
      change weight a b c*a^k + (weight b a c*b^k + (weight c a b*c^k +
        (low.mass*low.z^k + (high.mass*high.z^k + (singleDiagonal.mass*singleDiagonal.z^k + 0))))) = _
      rw [← add_assoc, ← add_assoc]
      rw [hm]
      interval_cases k <;> norm_num [residual,low,high,singleDiagonal,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,U,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleDiagonal,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,D,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleDiagonal,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,A,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleDiagonal,four,beta,Nat.factorial]
  · simp [Rule.nodes,r,count,Orbit.size,lp.ne',hp.ne',sp.ne',ly,hy,sy]

end SecondWitness
end
end Pyramid
