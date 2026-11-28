import Pyramid.Parameter

namespace Pyramid.Parameter
noncomputable section
open Centreline
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

def axisPolynomial (p : ℝ) := 267488067*p^6 - 1187680522*p^5 - 607008591*p^4 + 6569155684*p^3 - 204224075*p^2 - 9294382650*p - 3726399625
def diagonalPolynomial (p : ℝ) := 116258919*p^4 - 441394058*p^3 + 154876904*p^2 + 501620042*p + 149055985

private theorem fraction_pos (a b : ℝ) : 0 < a/b ↔ 0 < a*b := by
  rw [div_pos_iff, mul_pos_iff]

private theorem interval_coordinate {l r p : ℝ} (lo : l ≤ p) (hi : p < r) :
    ∃ t : ℝ, 0 ≤ t ∧ p=(l+r*t)/(1+t) := by
  let t := (p-l)/(r-p)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) (sub_pos.mpr hi).le
  refine ⟨t,ht,(eq_div_iff (by positivity : 1+t ≠ 0)).mpr ?_⟩
  dsimp [t]
  field_simp [(sub_pos.mpr hi).ne']; ring

/-- Exact arithmetic for the twelve strict tests in the classification. -/

private def momAxis (p : ℝ) : ℕ → ℝ
  | 0 => 2*(6967*p^4 - 33677*p^3 + 52529*p^2 - 15211*p - 32000)/(45*p^2*(29*p - 63)^2)
  | 1 => (7694*p^4 - 32109*p^3 + 27508*p^2 + 15743*p - 8000)/(45*p^2*(29*p - 63)^2)
  | 2 => (58835*p^4 - 238847*p^3 + 170873*p^2 + 157787*p - 14000)/(630*p^2*(29*p - 63)^2)
  | 3 => (63581*p^4 - 259973*p^3 + 197075*p^2 + 148169*p - 3500)/(1260*p^2*(29*p - 63)^2)
  | 4 => (73685*p^4 - 306348*p^3 + 260542*p^2 + 124628*p - 875)/(2520*p^2*(29*p - 63)^2)
  | _ => (372037*p^4 - 1571612*p^3 + 1472654*p^2 + 403844*p - 875)/(20160*p^2*(29*p - 63)^2)
private def checksAxis (p : ℝ) : ℕ → ℝ
  | 0 => -1600/(p*(p - 7)*(7*p - 9))
  | 1 => 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63))
  | 2 => 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63))
  | 3 => -(439*p^2 - 658*p - 1225)/1600
  | 4 => -(439*p^2 - 658*p - 1225)/(4*(7*p - 29)^2)
  | 5 => (227*p^2 - 434*p - 245)/(64*(7*p^2 - 14*p - 5))
  | 6 => (7694*p^4 - 32109*p^3 + 27508*p^2 + 15743*p - 8000)/(45*p^2*(29*p - 63)^2)
  | 7 => -(1283163*p^6 + 9241204*p^5 - 122502366*p^4 + 296272200*p^3 - 48458401*p^2 - 277101300*p - 67700500)/(396900*p^3*(29*p - 63)^3)
  | 8 => -(267488067*p^6 - 1187680522*p^5 - 607008591*p^4 + 6569155684*p^3 - 204224075*p^2 - 9294382650*p - 3726399625)/(8001504000*p^3*(29*p - 63)^3)
  | 9 => (1248*p^4 - 7049*p^3 + 15510*p^2 - 9233*p - 11200)/(9*p^2*(29*p - 63)^2)
  | 10 => -(922229*p^6 + 79873136*p^5 - 656358542*p^4 + 1329265308*p^3 + 288280925*p^2 - 1697650500*p - 721157500)/(396900*p^3*(29*p - 63)^3)
  | _ => -(671*p^2 - 1162*p - 1225)*(2563*p^4 + 5852*p^3 - 90174*p^2 + 111356*p + 86035)/(45722880*p^3*(29*p - 63)^3)
private theorem simplifyAxis (p : ℝ) (hp : p < 0) :
    (∀ k ≤ 5, h true p k = momAxis p k) ∧
    (horizontal true p ↔ ∀ i < 6, 0 < checksAxis p i) := by
  have n0 : p ≠ 0 := hp.ne
  have n1 : p-7 ≠ 0 := by linarith
  have n2 : 7*p-9 ≠ 0 := by linarith
  have n3 : 29*p-63 ≠ 0 := by linarith
  have n4 : 7*p-29 ≠ 0 := by linarith
  have qp : q p-p = -(p - 7)*(7*p - 9)/(7*p - 29) := by unfold q; field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have pq : p-q p = (p - 7)*(7*p - 9)/(7*p - 29) := by unfold q; field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have aq : a p = -1600/(p*(p - 7)*(7*p - 9)) := by
    simp only [a,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have bq : b p = 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63)) := by
    simp only [b,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have eq : ell p = 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63)) := by
    rw [ell,aq,bq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have fq : fx true p = -8*(29*p - 63)/((p - 7)*(7*p - 9)) := by
    simp only [fx,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith)
  have gq : fy true p = 8*p*(7*p - 29)/((p - 7)*(7*p - 9)) := by
    simp only [fy,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith)
  have mass0 : mass (a p) (fx true p) = -64000/(63*p^2*(p - 7)*(7*p - 9)*(29*p - 63)) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have mass1 : mass (b p) (fy true p) = 2*(7*p - 29)^5/(315*p*(p - 7)*(7*p - 9)*(29*p - 63)^2) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have mass2 : mass (ell p) (L true) = 1024*(7*p^2 - 14*p - 5)^2/(63*p^2*(29*p - 63)^2) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  constructor
  · intro k hk
    interval_cases k <;> simp only [h,mass0,mass1,mass2,q,height,momAxis,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  by_cases g : 7*p^2-14*p-5 = 0
  · have ez : ell p = 0 := by rw [eq,g]; ring
    constructor
    · intro e; exact False.elim ((ne_of_gt e.2.2.1) ez)
    · intro all; have hh := all 2 (by decide); simp [checksAxis,g] at hh
  · have identity : (gap true p (a p) (fx true p) = checksAxis p 3) ∧
        gap true (q p) (b p) (fy true p) = checksAxis p 4 ∧ gap (!true) 0 (ell p) (L true) = checksAxis p 5 := by
      refine ⟨?_,?_,?_⟩ <;> simp only [gap,height,aq,bq,eq,fq,gq,L,q,checksAxis,Bool.not_true,Bool.not_false, reduceCtorEq,ite_true,ite_false] <;> field_simp (disch := first | assumption | positivity | linarith | intro he; apply g; linear_combination he | nlinarith [sq_pos_of_ne_zero g]) <;> ring
    rw [horizontal,identity.1,identity.2.1,identity.2.2,aq,bq,eq]
    constructor
    · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i hi
      interval_cases i <;> assumption
    · intro all; exact ⟨all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide),all 5 (by decide)⟩
private theorem residualAxis (p : ℝ) (hp : p < 0) :
    tests (h true p) ↔ ∀ i, 6 ≤ i → i < 12 → 0 < checksAxis p i := by
  have n0 : p ≠ 0 := hp.ne
  have n1 : p-7 ≠ 0 := by linarith
  have n2 : 7*p-9 ≠ 0 := by linarith
  have n3 : 29*p-63 ≠ 0 := by linarith
  have n4 : 7*p-29 ≠ 0 := by linarith
  have hm := (simplifyAxis p hp).1
  unfold tests minors
  rw [hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),hm 5 (by decide)]
  have m6 : momAxis p 1 = checksAxis p 6 := by
    simp only [momAxis,checksAxis,det3]
  have m7 : momAxis p 1*momAxis p 3 - (momAxis p 2)^2 = checksAxis p 7 := by
    simp only [momAxis,checksAxis,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m8 : det3 (momAxis p 1) (momAxis p 2) (momAxis p 3) (momAxis p 4) (momAxis p 5) = checksAxis p 8 := by
    simp only [momAxis,checksAxis,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m9 : (momAxis p 0 - momAxis p 1) = checksAxis p 9 := by
    simp only [momAxis,checksAxis,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m10 : (momAxis p 0 - momAxis p 1)*(momAxis p 2 - momAxis p 3) - ((momAxis p 1 - momAxis p 2))^2 = checksAxis p 10 := by
    simp only [momAxis,checksAxis,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m11 : det3 ((momAxis p 0 - momAxis p 1)) ((momAxis p 1 - momAxis p 2)) ((momAxis p 2 - momAxis p 3)) ((momAxis p 3 - momAxis p 4)) ((momAxis p 4 - momAxis p 5)) = checksAxis p 11 := by
    simp only [momAxis,checksAxis,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  rw [m8,m11,m7,m10,m9,m6]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f⟩ i lo hi
    interval_cases i <;> assumption
  · intro all; exact ⟨⟨all 6 (by decide) (by decide), all 7 (by decide) (by decide), all 8 (by decide) (by decide)⟩,all 9 (by decide) (by decide),all 10 (by decide) (by decide),all 11 (by decide) (by decide)⟩
private theorem allAxis (p : ℝ) (hp : p < 0) : admissible true p ↔ ∀ i < 12, 0 < checksAxis p i := by
  rw [admissible,completion_iff,(simplifyAxis p hp).2,residualAxis p hp]
  constructor
  · rintro ⟨left,right⟩ i hi; by_cases h : i < 6
    · exact left i h
    · exact right i (by omega) hi
  · intro all; exact ⟨fun i hi => all i (by omega), fun i _ hi => all i hi⟩
private def momDiagonal (p : ℝ) : ℕ → ℝ
  | 0 => -4*(49268*p^4 - 178213*p^3 + 10786*p^2 + 284011*p + 80000)/(225*p^2*(29*p - 63)^2)
  | 1 => (6193*p^4 - 40488*p^3 + 112661*p^2 - 102914*p - 40000)/(225*p^2*(29*p - 63)^2)
  | 2 => (123641*p^4 - 534611*p^3 + 565127*p^2 + 40187*p - 35000)/(1575*p^2*(29*p - 63)^2)
  | 3 => (159257*p^4 - 679217*p^3 + 670709*p^2 + 118769*p - 8750)/(3150*p^2*(29*p - 63)^2)
  | 4 => (384433*p^4 - 1644468*p^3 + 1650926*p^2 + 234556*p - 4375)/(12600*p^2*(29*p - 63)^2)
  | _ => (1949969*p^4 - 8384404*p^3 + 8647438*p^2 + 792988*p - 4375)/(100800*p^2*(29*p - 63)^2)
private def checksDiagonal (p : ℝ) : ℕ → ℝ
  | 0 => -1600/(p*(p - 7)*(7*p - 9))
  | 1 => 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63))
  | 2 => 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63))
  | 3 => -(111*p^2 - 182*p - 245)/320
  | 4 => -5*(111*p^2 - 182*p - 245)/(4*(7*p - 29)^2)
  | 5 => (1251*p^2 - 2422*p - 1225)/(320*(7*p^2 - 14*p - 5))
  | 6 => (6193*p^4 - 40488*p^3 + 112661*p^2 - 102914*p - 40000)/(225*p^2*(29*p - 63)^2)
  | 7 => -(163243059*p^6 - 954462572*p^5 + 1401947316*p^4 + 609063462*p^3 - 1463922931*p^2 - 679964250*p - 67700500)/(992250*p^3*(29*p - 63)^3)
  | 8 => -(7*p^2 - 14*p - 5)*(116258919*p^4 - 441394058*p^3 + 154876904*p^2 + 501620042*p + 149055985)/(4000752000*p^3*(29*p - 63)^3)
  | 9 => -(40653*p^4 - 150668*p^3 + 31161*p^2 + 206626*p + 56000)/(45*p^2*(29*p - 63)^2)
  | 10 => -(7*p^2 - 14*p - 5)*(27219661*p^4 - 103134444*p^3 + 34588789*p^2 + 122246810*p + 28846300)/(198450*p^3*(29*p - 63)^3)
  | _ => -(7*p^2 - 14*p - 5)^2*(52241*p^2 - 92722*p - 86035)/(2332800*p^3*(29*p - 63)^3)
private theorem simplifyDiagonal (p : ℝ) (hp : p < 0) :
    (∀ k ≤ 5, h false p k = momDiagonal p k) ∧
    (horizontal false p ↔ ∀ i < 6, 0 < checksDiagonal p i) := by
  have n0 : p ≠ 0 := hp.ne
  have n1 : p-7 ≠ 0 := by linarith
  have n2 : 7*p-9 ≠ 0 := by linarith
  have n3 : 29*p-63 ≠ 0 := by linarith
  have n4 : 7*p-29 ≠ 0 := by linarith
  have qp : q p-p = -(p - 7)*(7*p - 9)/(7*p - 29) := by unfold q; field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have pq : p-q p = (p - 7)*(7*p - 9)/(7*p - 29) := by unfold q; field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have aq : a p = -1600/(p*(p - 7)*(7*p - 9)) := by
    simp only [a,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have bq : b p = 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63)) := by
    simp only [b,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have eq : ell p = 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63)) := by
    rw [ell,aq,bq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have fq : fx false p = -20*(29*p - 63)/((p - 7)*(7*p - 9)) := by
    simp only [fx,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith)
  have gq : fy false p = 20*p*(7*p - 29)/((p - 7)*(7*p - 9)) := by
    simp only [fy,pq,qp]
    simp only [q,B,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith)
  have mass0 : mass (a p) (fx false p) = -25600/(63*p^2*(p - 7)*(7*p - 9)*(29*p - 63)) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have mass1 : mass (b p) (fy false p) = 4*(7*p - 29)^5/(1575*p*(p - 7)*(7*p - 9)*(29*p - 63)^2) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have mass2 : mass (ell p) (L false) = 2560*(7*p^2 - 14*p - 5)^2/(63*p^2*(29*p - 63)^2) := by
    simp only [mass,aq,bq,eq,fq,gq,L,ite_true,ite_false,reduceCtorEq]
    field_simp (disch := first | assumption | positivity | linarith) <;> ring
  constructor
  · intro k hk
    interval_cases k <;> simp only [h,mass0,mass1,mass2,q,height,momDiagonal,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  by_cases g : 7*p^2-14*p-5 = 0
  · have ez : ell p = 0 := by rw [eq,g]; ring
    constructor
    · intro e; exact False.elim ((ne_of_gt e.2.2.1) ez)
    · intro all; have hh := all 2 (by decide); simp [checksDiagonal,g] at hh
  · have identity : (gap false p (a p) (fx false p) = checksDiagonal p 3) ∧
        gap false (q p) (b p) (fy false p) = checksDiagonal p 4 ∧ gap (!false) 0 (ell p) (L false) = checksDiagonal p 5 := by
      refine ⟨?_,?_,?_⟩ <;> simp only [gap,height,aq,bq,eq,fq,gq,L,q,checksDiagonal,Bool.not_true,Bool.not_false, reduceCtorEq,ite_true,ite_false] <;> field_simp (disch := first | assumption | positivity | linarith | intro he; apply g; linear_combination he | nlinarith [sq_pos_of_ne_zero g]) <;> ring
    rw [horizontal,identity.1,identity.2.1,identity.2.2,aq,bq,eq]
    constructor
    · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i hi
      interval_cases i <;> assumption
    · intro all; exact ⟨all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide),all 5 (by decide)⟩
private theorem residualDiagonal (p : ℝ) (hp : p < 0) :
    tests (h false p) ↔ ∀ i, 6 ≤ i → i < 12 → 0 < checksDiagonal p i := by
  have n0 : p ≠ 0 := hp.ne
  have n1 : p-7 ≠ 0 := by linarith
  have n2 : 7*p-9 ≠ 0 := by linarith
  have n3 : 29*p-63 ≠ 0 := by linarith
  have n4 : 7*p-29 ≠ 0 := by linarith
  have hm := (simplifyDiagonal p hp).1
  unfold tests minors
  rw [hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),hm 5 (by decide)]
  have m6 : momDiagonal p 1 = checksDiagonal p 6 := by
    simp only [momDiagonal,checksDiagonal,det3]
  have m7 : momDiagonal p 1*momDiagonal p 3 - (momDiagonal p 2)^2 = checksDiagonal p 7 := by
    simp only [momDiagonal,checksDiagonal,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m8 : det3 (momDiagonal p 1) (momDiagonal p 2) (momDiagonal p 3) (momDiagonal p 4) (momDiagonal p 5) = checksDiagonal p 8 := by
    simp only [momDiagonal,checksDiagonal,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m9 : (momDiagonal p 0 - momDiagonal p 1) = checksDiagonal p 9 := by
    simp only [momDiagonal,checksDiagonal,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m10 : (momDiagonal p 0 - momDiagonal p 1)*(momDiagonal p 2 - momDiagonal p 3) - ((momDiagonal p 1 - momDiagonal p 2))^2 = checksDiagonal p 10 := by
    simp only [momDiagonal,checksDiagonal,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  have m11 : det3 ((momDiagonal p 0 - momDiagonal p 1)) ((momDiagonal p 1 - momDiagonal p 2)) ((momDiagonal p 2 - momDiagonal p 3)) ((momDiagonal p 3 - momDiagonal p 4)) ((momDiagonal p 4 - momDiagonal p 5)) = checksDiagonal p 11 := by
    simp only [momDiagonal,checksDiagonal,det3] <;> field_simp (disch := first | assumption | positivity | linarith) <;> ring
  rw [m8,m11,m7,m10,m9,m6]
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f⟩ i lo hi
    interval_cases i <;> assumption
  · intro all; exact ⟨⟨all 6 (by decide) (by decide), all 7 (by decide) (by decide), all 8 (by decide) (by decide)⟩,all 9 (by decide) (by decide),all 10 (by decide) (by decide),all 11 (by decide) (by decide)⟩
private theorem allDiagonal (p : ℝ) (hp : p < 0) : admissible false p ↔ ∀ i < 12, 0 < checksDiagonal p i := by
  rw [admissible,completion_iff,(simplifyDiagonal p hp).2,residualDiagonal p hp]
  constructor
  · rintro ⟨left,right⟩ i hi; by_cases h : i < 6
    · exact left i h
    · exact right i (by omega) hi
  · intro all; exact ⟨fun i hi => all i (by omega), fun i _ hi => all i hi⟩
private theorem AxisPositive0 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 0 := by
  change 0 < -1600/(p*(p - 7)*(7*p - 9))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive1 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 1 := by
  change 0 < 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive2 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 2 := by
  change 0 < 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive3 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 3 := by
  change 0 < -(439*p^2 - 658*p - 1225)/1600
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive4 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 4 := by
  change 0 < -(439*p^2 - 658*p - 1225)/(4*(7*p - 29)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive5 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 5 := by
  change 0 < (227*p^2 - 434*p - 245)/(64*(7*p^2 - 14*p - 5))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive6 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 6 := by
  change 0 < (7694*p^4 - 32109*p^3 + 27508*p^2 + 15743*p - 8000)/(45*p^2*(29*p - 63)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive7 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 7 := by
  change 0 < -(1283163*p^6 + 9241204*p^5 - 122502366*p^4 + 296272200*p^3 - 48458401*p^2 - 277101300*p - 67700500)/(396900*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive9 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 9 := by
  change 0 < (1248*p^4 - 7049*p^3 + 15510*p^2 - 9233*p - 11200)/(9*p^2*(29*p - 63)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive10 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 10 := by
  change 0 < -(922229*p^6 + 79873136*p^5 - 656358542*p^4 + 1329265308*p^3 + 288280925*p^2 - 1697650500*p - 721157500)/(396900*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem AxisPositive11 (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-93/100:ℝ)) : 0 < checksAxis p 11 := by
  change 0 < -(671*p^2 - 1162*p - 1225)*(2563*p^4 + 5852*p^3 - 90174*p^2 + 111356*p + 86035)/(45722880*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-93/100:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem axisImpossibleUpper (p : ℝ) (lo : (-11/20:ℝ) ≤ p) (hi : p < (0:ℝ)) : checksAxis p 6 < 0 := by
  change (7694*p^4 - 32109*p^3 + 27508*p^2 + 15743*p - 8000)/(45*p^2*(29*p - 63)^2) < 0
  apply neg_pos.mp
  rw [← neg_div,fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-11/20:ℝ)) (r := (0:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem axisOutsideBracket (p : ℝ) (lo : (-93/100:ℝ) ≤ p) (hi : p < (-11/20:ℝ)) : 0 < axisPolynomial p := by
  unfold axisPolynomial
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-93/100:ℝ)) (r := (-11/20:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive0 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 0 := by
  change 0 < -1600/(p*(p - 7)*(7*p - 9))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive1 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 1 := by
  change 0 < 4*(7*p - 29)^3/((p - 7)*(7*p - 9)*(29*p - 63))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive2 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 2 := by
  change 0 < 320*(7*p^2 - 14*p - 5)/(p*(29*p - 63))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive3 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 3 := by
  change 0 < -(111*p^2 - 182*p - 245)/320
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive4 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 4 := by
  change 0 < -5*(111*p^2 - 182*p - 245)/(4*(7*p - 29)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive5 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 5 := by
  change 0 < (1251*p^2 - 2422*p - 1225)/(320*(7*p^2 - 14*p - 5))
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive6 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 6 := by
  change 0 < (6193*p^4 - 40488*p^3 + 112661*p^2 - 102914*p - 40000)/(225*p^2*(29*p - 63)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive7 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 7 := by
  change 0 < -(163243059*p^6 - 954462572*p^5 + 1401947316*p^4 + 609063462*p^3 - 1463922931*p^2 - 679964250*p - 67700500)/(992250*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive9 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 9 := by
  change 0 < -(40653*p^4 - 150668*p^3 + 31161*p^2 + 206626*p + 56000)/(45*p^2*(29*p - 63)^2)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive10 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 10 := by
  change 0 < -(7*p^2 - 14*p - 5)*(27219661*p^4 - 103134444*p^3 + 34588789*p^2 + 122246810*p + 28846300)/(198450*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem DiagonalPositive11 (p : ℝ) (lo : (-64/125:ℝ) ≤ p) (hi : p < (-111/250:ℝ)) : 0 < checksDiagonal p 11 := by
  change 0 < -(7*p^2 - 14*p - 5)^2*(52241*p^2 - 92722*p - 86035)/(2332800*p^3*(29*p - 63)^3)
  rw [fraction_pos]
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-64/125:ℝ)) (r := (-111/250:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem diagonalBelow (p : ℝ) (lo : (-1:ℝ) ≤ p) (hi : p < (-64/125:ℝ)) : 0 < diagonalPolynomial p := by
  unfold diagonalPolynomial
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-1:ℝ)) (r := (-64/125:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
private theorem diagonalAbove (p : ℝ) (lo : (-111/250:ℝ) ≤ p) (hi : p < (0:ℝ)) : 0 < diagonalPolynomial p := by
  unfold diagonalPolynomial
  obtain ⟨t,ht,rfl⟩ := interval_coordinate (l := (-111/250:ℝ)) (r := (0:ℝ)) lo hi
  field_simp <;> ring_nf <;> positivity
def window (axis : Bool) (p : ℝ) : Prop :=
  if axis then p < -11/20 ∧ axisPolynomial p < 0 else diagonalPolynomial p < 0

theorem parameter_tests_iff (axis : Bool) (p : ℝ) (low : -1 < p) (hp : p < 0) :
    admissible axis p ↔ window axis p := by
  have den : 0 < p^3*(29*p-63)^3 := by
    have base : 0 < p*(29*p-63) := mul_pos_of_neg_of_neg hp (by linarith)
    simpa [mul_pow] using pow_pos base 3
  have d2 : 0 < p*(29*p-63) := mul_pos_of_neg_of_neg hp (by linarith)
  cases axis
  · rw [allDiagonal p hp]
    simp only [window, reduceCtorEq, ite_true, ite_false]
    have d : 0 < 4000752000*p^3*(29*p-63)^3 := by rw [mul_assoc]; positivity
    have eq (g : 0 < 7*p^2-14*p-5) : 0 < checksDiagonal p 8 ↔ diagonalPolynomial p < 0 := by
      change 0 < -(7*p^2-14*p-5)*diagonalPolynomial p / _ ↔ _
      rw [div_pos_iff_of_pos_right d,neg_mul,neg_pos,mul_neg_iff]
      simp [g,g.not_gt]
    constructor
    · intro all
      have ell := all 2 (by decide)
      change 0 < 320*(7*p^2-14*p-5)/_ at ell
      have g : 0 < 7*p^2-14*p-5 := by linarith [(div_pos_iff_of_pos_right d2).mp ell]
      exact (eq g).mp (all 8 (by decide))
    intro neg
    have left : -64/125 ≤ p := le_of_not_gt (fun tooLow => neg.not_gt (diagonalBelow p low.le tooLow))
    have right : p < -111/250 := lt_of_not_ge (fun tooHigh => neg.not_gt (diagonalAbove p tooHigh hp))
    have ell := DiagonalPositive2 p left right
    change 0 < 320*(7*p^2-14*p-5)/_ at ell
    have g : 0 < 7*p^2-14*p-5 := by linarith [(div_pos_iff_of_pos_right d2).mp ell]
    intro i hi
    interval_cases i
    · exact DiagonalPositive0 p left right
    · exact DiagonalPositive1 p left right
    · exact DiagonalPositive2 p left right
    · exact DiagonalPositive3 p left right
    · exact DiagonalPositive4 p left right
    · exact DiagonalPositive5 p left right
    · exact DiagonalPositive6 p left right
    · exact DiagonalPositive7 p left right
    · exact (eq g).mpr neg
    · exact DiagonalPositive9 p left right
    · exact DiagonalPositive10 p left right
    · exact DiagonalPositive11 p left right
  · rw [allAxis p hp]
    simp only [window, reduceCtorEq, ite_true, ite_false]
    have d : 0 < 8001504000*p^3*(29*p-63)^3 := by rw [mul_assoc]; positivity
    have eq : 0 < checksAxis p 8 ↔ axisPolynomial p < 0 := by
      change 0 < -(axisPolynomial p)/_ ↔ _
      rw [div_pos_iff_of_pos_right d,neg_pos]
    constructor
    · intro all
      exact ⟨lt_of_not_ge (fun hn => (all 6 (by decide)).not_gt (axisImpossibleUpper p hn hp)),
        eq.mp (all 8 (by decide))⟩
    rintro ⟨upper,neg⟩
    have left := le_of_lt low
    have right : p < -93/100 := lt_of_not_ge (fun hn => neg.not_gt (axisOutsideBracket p hn upper))
    intro i hi
    interval_cases i
    · exact AxisPositive0 p left right
    · exact AxisPositive1 p left right
    · exact AxisPositive2 p left right
    · exact AxisPositive3 p left right
    · exact AxisPositive4 p left right
    · exact AxisPositive5 p left right
    · exact AxisPositive6 p left right
    · exact AxisPositive7 p left right
    · exact eq.mpr neg
    · exact AxisPositive9 p left right
    · exact AxisPositive10 p left right
    · exact AxisPositive11 p left right

private theorem axisOrder (x y : ℝ) (lo : -931/1000 ≤ x) (xy : x<y) (hi : y ≤ -930/1000) :
    axisPolynomial x < axisPolynomial y := by
  let slope (x y : ℝ) := 267488067*x^5 + 267488067*x^4*y - 1187680522*x^4 + 267488067*x^3*y^2 - 1187680522*x^3*y - 607008591*x^3 + 267488067*x^2*y^3 - 1187680522*x^2*y^2 - 607008591*x^2*y + 6569155684*x^2 + 267488067*x*y^4 - 1187680522*x*y^3 - 607008591*x*y^2 + 6569155684*x*y - 204224075*x + 267488067*y^5 - 1187680522*y^4 - 607008591*y^3 + 6569155684*y^2 - 204224075*y - 9294382650
  have pos : 0 < slope x y := by
    obtain ⟨t,ht,hx⟩ := interval_coordinate (l := (-931:ℝ)/1000) (r := (-929:ℝ)/1000) lo (show x < _ by linarith)
    obtain ⟨s,hs,hy⟩ := interval_coordinate (l := (-931:ℝ)/1000) (r := (-929:ℝ)/1000) (show _ ≤ y by linarith) (show y < _ by linarith)
    rw [hx,hy]; unfold slope; field_simp <;> ring_nf <;> positivity
  have id : axisPolynomial y-axisPolynomial x = (y-x)*slope x y := by unfold axisPolynomial slope; ring
  linarith only [id,mul_pos (sub_pos.mpr xy) pos]

private theorem diagonalLowOrder (x y : ℝ) (lo : -512/1000 ≤ x) (xy : x<y) (hi : y ≤ -511/1000) :
    diagonalPolynomial y < diagonalPolynomial x := by
  let slope (x y : ℝ) := -116258919*x^3 - 116258919*x^2*y + 441394058*x^2 - 116258919*x*y^2 + 441394058*x*y - 154876904*x - 116258919*y^3 + 441394058*y^2 - 154876904*y - 501620042
  have pos : 0 < slope x y := by
    obtain ⟨t,ht,hx⟩ := interval_coordinate (l := (-512:ℝ)/1000) (r := (-510:ℝ)/1000) lo (show x < _ by linarith)
    obtain ⟨s,hs,hy⟩ := interval_coordinate (l := (-512:ℝ)/1000) (r := (-510:ℝ)/1000) (show _ ≤ y by linarith) (show y < _ by linarith)
    rw [hx,hy]; unfold slope; field_simp <;> ring_nf <;> positivity
  have id : diagonalPolynomial x-diagonalPolynomial y = (y-x)*slope x y := by unfold diagonalPolynomial slope; ring
  linarith only [id,mul_pos (sub_pos.mpr xy) pos]

private theorem diagonalHighOrder (x y : ℝ) (lo : -445/1000 ≤ x) (xy : x<y) (hi : y ≤ -444/1000) :
    diagonalPolynomial x < diagonalPolynomial y := by
  let slope (x y : ℝ) := 116258919*x^3 + 116258919*x^2*y - 441394058*x^2 + 116258919*x*y^2 - 441394058*x*y + 154876904*x + 116258919*y^3 - 441394058*y^2 + 154876904*y + 501620042
  have pos : 0 < slope x y := by
    obtain ⟨t,ht,hx⟩ := interval_coordinate (l := (-445:ℝ)/1000) (r := (-443:ℝ)/1000) lo (show x < _ by linarith)
    obtain ⟨s,hs,hy⟩ := interval_coordinate (l := (-445:ℝ)/1000) (r := (-443:ℝ)/1000) (show _ ≤ y by linarith) (show y < _ by linarith)
    rw [hx,hy]; unfold slope; field_simp <;> ring_nf <;> positivity
  have id : diagonalPolynomial y-diagonalPolynomial x = (y-x)*slope x y := by unfold diagonalPolynomial slope; ring
  linarith only [id,mul_pos (sub_pos.mpr xy) pos]

private theorem axisLowNegative (p : ℝ) (lo : -1 ≤ p) (hi : p < -931/1000) : axisPolynomial p < 0 := by
  obtain ⟨t,ht,rfl⟩ := interval_coordinate lo hi
  apply neg_pos.mp
  unfold axisPolynomial; field_simp <;> ring_nf <;> positivity

private theorem diagonalMidNegative (p : ℝ) (lo : -511/1000 ≤ p) (hi : p < -445/1000) : diagonalPolynomial p < 0 := by
  obtain ⟨t,ht,rfl⟩ := interval_coordinate lo hi
  apply neg_pos.mp
  unfold diagonalPolynomial; field_simp <;> ring_nf <;> positivity

/-- Exact endpoints and their defining brackets. Each branch is parametrized
by a single open interval, with no exceptional interior parameters. -/
theorem family_intervals :
    ∃ α β γ : ℝ,
      (-931/1000 < α ∧ α < -930/1000 ∧ axisPolynomial α = 0) ∧
      (-512/1000 < β ∧ β < -511/1000 ∧ diagonalPolynomial β = 0) ∧
      (-445/1000 < γ ∧ γ < -444/1000 ∧ diagonalPolynomial γ = 0) ∧
      ∀ p : ℝ, -1<p → p<0 →
        (admissible true p ↔ p<α) ∧ (admissible false p ↔ β<p ∧ p<γ) := by
  have root {f : ℝ → ℝ} {l r : ℝ} (fl : f l < 0) (fr : 0 < f r) (lr : l < r)
      (cont : Continuous f) : ∃ x, l<x ∧ x<r ∧ f x=0 := by
    obtain ⟨x,h,hx⟩ := intermediate_value_Icc lr.le cont.continuousOn
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨fl.le,fr.le⟩)
    exact ⟨x,lt_of_le_of_ne h.1 (by rintro rfl; linarith),
      lt_of_le_of_ne h.2 (by rintro rfl; linarith),hx⟩
  obtain ⟨α,al,ar,ae⟩ := root (f := axisPolynomial) (l := -931/1000) (r := -930/1000)
    (by norm_num [axisPolynomial]) (by norm_num [axisPolynomial]) (by norm_num)
    (by unfold axisPolynomial; fun_prop)
  obtain ⟨β,bl,br,be⟩ := root (f := fun x => -diagonalPolynomial x) (l := -512/1000) (r := -511/1000)
    (by norm_num [diagonalPolynomial]) (by norm_num [diagonalPolynomial]) (by norm_num)
    (by unfold diagonalPolynomial; fun_prop)
  obtain ⟨γ,cl,cr,ce⟩ := root (f := diagonalPolynomial) (l := -445/1000) (r := -444/1000)
    (by norm_num [diagonalPolynomial]) (by norm_num [diagonalPolynomial]) (by norm_num)
    (by unfold diagonalPolynomial; fun_prop)
  change -diagonalPolynomial β = 0 at be
  have be' : diagonalPolynomial β=0 := by linarith
  refine ⟨α,β,γ,⟨al,ar,ae⟩,⟨bl,br,be'⟩,⟨cl,cr,ce⟩,?_⟩
  intro p lo hi
  rw [parameter_tests_iff true p lo hi,parameter_tests_iff false p lo hi]
  change (p < -11/20 ∧ axisPolynomial p<0 ↔ p<α) ∧
    (diagonalPolynomial p<0 ↔ β<p ∧ p<γ)
  constructor
  · constructor
    · rintro ⟨bound,sgn⟩
      have top : p < -93/100 := lt_of_not_ge (fun h => sgn.not_gt (axisOutsideBracket p h bound))
      rcases lt_trichotomy p α with h|rfl|h
      · exact h
      · linarith
      · linarith [axisOrder α p al.le h (by linarith)]
    · intro h
      refine ⟨by linarith,?_⟩
      by_cases side : p < -931/1000
      · exact axisLowNegative p lo.le side
      · linarith [axisOrder p α (by linarith) h ar.le]
  · constructor
    · intro sgn
      have left : -64/125 ≤ p := le_of_not_gt (fun h => sgn.not_gt (diagonalBelow p lo.le h))
      have right : p < -111/250 := lt_of_not_ge (fun h => sgn.not_gt (diagonalAbove p h hi))
      constructor
      · rcases lt_trichotomy β p with h|rfl|h
        · exact h
        · linarith
        · linarith [diagonalLowOrder p β (by linarith) h br.le]
      · rcases lt_trichotomy p γ with h|rfl|h
        · exact h
        · linarith
        · linarith [diagonalHighOrder γ p cl.le h (by linarith)]
    · rintro ⟨lb,ub⟩
      by_cases side : p < -511/1000
      · linarith [diagonalLowOrder β p bl.le lb side.le]
      by_cases middle : p < -445/1000
      · exact diagonalMidNegative p (le_of_not_gt side) middle
      · linarith [diagonalHighOrder p γ (le_of_not_gt middle) ub cr.le]

end
end Pyramid.Parameter
