import Pyramid.Exclusion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

namespace Pyramid
noncomputable section
namespace Witness15

/-- Integer polynomial orthogonal to 1,z,z² for the remaining centreline moments. -/
def cubic (z : ℝ) := 191311184*z^3 - 195945242*z^2 + 41274922*z - 126799

private theorem roots : ∃ a b c : ℝ,
    a ∈ Set.Icc (3/1000) (4/1000) ∧ b ∈ Set.Icc (29/100) (30/100) ∧
    c ∈ Set.Icc (72/100) (74/100) ∧ cubic a = 0 ∧ cubic b = 0 ∧ cubic c = 0 := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  have up (l h : ℝ) (ordered : l ≤ h) (lo : cubic l ≤ 0) (hi : 0 ≤ cubic h) :=
    intermediate_value_Icc ordered cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  have down (l h : ℝ) (ordered : l ≤ h) (lo : 0 ≤ cubic l) (hi : cubic h ≤ 0) :=
    intermediate_value_Icc' ordered cont.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hi,lo⟩)
  obtain ⟨a,ha,ea⟩ := up (3/1000) (4/1000) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨b,hb,eb⟩ := down (29/100) (30/100) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  obtain ⟨c,hc,ec⟩ := up (72/100) (74/100) (by norm_num) (by norm_num [cubic]) (by norm_num [cubic])
  exact ⟨a,b,c,ha,hb,hc,ea,eb,ec⟩

/-- Moments of the volume remaining after subtracting the three off-centre orbits. -/
def residual : ℕ → ℝ
  | 0 => 17384/43245
  | 1 => 641/4805
  | 2 => 4115/60543
  | 3 => 24883/605430
  | 4 => 1481/53816
  | _ => 375157/19373760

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
  have recur (j : ℕ) : 191311184*W (j+3) - 195945242*W (j+2) + 41274922*W (j+1) - 126799*W j = 0 := by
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
    (ha : a ∈ Set.Icc (3/1000) (4/1000)) (hb : b ∈ Set.Icc (29/100) (30/100))
    (hc : c ∈ Set.Icc (72/100) (74/100)) :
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

def center (z m : ℝ) (hz : 0 < z) (ht : z < 1) (hm : 0 < m) : Orbit where
  x := 0
  y := 0
  z := z
  mass := m
  hy := le_rfl
  hxy := le_rfl
  hz := hz
  interior := by change 0 < 1-z; linarith
  positive := hm

/-- One four-point orbit. The input d is the square of its positive radius. -/
def four (diagonal : Bool) (d z m : ℝ) (hd : 0 < d) (hz : 0 < z)
    (ht : z < 1) (bound : d < (1-z)^2) (hm : 0 < m) : Orbit where
  x := Real.sqrt d
  y := if diagonal then Real.sqrt d else 0
  z := z
  mass := m
  hy := by split <;> positivity
  hxy := by split <;> first | exact le_rfl | positivity
  hz := hz
  interior := by
    change Real.sqrt d < 1-z
    have hs := Real.sq_sqrt hd.le
    by_contra! hn
    have := mul_self_le_mul_self (by linarith : 0 ≤ 1-z) hn
    nlinarith
  positive := hm

private def low := four true (31/64) (1/16) (32768/146475)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private def high := four true (31/169) (11/26) (1485172/4540725)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private def singleAxis := four false (31/60) (1/8) (2560/6727)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- An explicit algebraic certificate of existence. -/
theorem exists_diagonal_pair : ∃ r : Rule, DegreeFive r ∧ r.nodes = 15 ∧
    ∃ a b d, r.off = [a,b,d] ∧ a.y = a.x ∧ b.y = b.x ∧ d.y = 0 := by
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
  have sp : 0 < singleAxis.x := Real.sqrt_pos.2 (by norm_num)
  let r : Rule := {
    centers := [ca, cb, cc]
    off := [low, high, singleAxis]
    onAxis := by simp [ca,cb,cc,center]
    away := by simp [lp,hp,sp]
    distinct := by
      have lh : low.z ≠ high.z := by norm_num [low,high,four]
      have ls : low.z ≠ singleAxis.z := by norm_num [low,singleAxis,four]
      have hs : high.z ≠ singleAxis.z := by norm_num [high,singleAxis,four]
      simp [ca,cb,cc,center,ab.ne,bc.ne,ac.ne,lp.ne,hp.ne,sp.ne,lh,ls,hs]
  }
  have squares : low.x^2 = 31/64 ∧ high.x^2 = 31/169 ∧ singleAxis.x^2 = 31/60 :=
    ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  have ly : low.y = low.x := rfl
  have hy : high.y = high.x := rfl
  have sy : singleAxis.y = 0 := rfl
  refine ⟨r, ?_, ?_, low, high, singleAxis, rfl, ly, hy, sy⟩
  · constructor
    · intro k hk
      have hm := center_moments ab bc ea eb ec k hk
      change weight a b c*a^k + (weight b a c*b^k + (weight c a b*c^k +
        (low.mass*low.z^k + (high.mass*high.z^k + (singleAxis.mass*singleAxis.z^k + 0))))) = _
      rw [← add_assoc, ← add_assoc]
      rw [hm]
      interval_cases k <;> norm_num [residual,low,high,singleAxis,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,U,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleAxis,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,D,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleAxis,four,beta,Nat.factorial]
    · intro k hk
      interval_cases k <;> simp only [r,total,List.map_cons,List.map_nil,List.sum_cons,
        List.sum_nil,A,ly,hy,sy,squares.1,squares.2.1,squares.2.2] <;>
        norm_num [low,high,singleAxis,four,beta,Nat.factorial]
  · simp [Rule.nodes,r,count,Orbit.size,lp.ne',hp.ne',sp.ne',ly,hy,sy]

theorem exists_rule : ∃ r : Rule, DegreeFive r ∧ r.nodes = 15 := by
  obtain ⟨r,e,n,_⟩ := exists_diagonal_pair
  exact ⟨r,e,n⟩

end Witness15

/-- The exact minimum number of nodes for the positive, strictly interior,
fully square-symmetric degree-five pyramid cubature problem. -/
theorem minimum_fifteen : Minimum 15 :=
  ⟨Witness15.exists_rule, degreeFive_lower_bound⟩

end
end Pyramid
