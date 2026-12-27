module
public import LeapsInBounds.Proofs.BookRamsey915.ColumnRange

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

lemma vx (i : V) : (kind G i).x = G.low i := rfl
lemma vd (i : V) : (kind G i).d = d G i := rfl
lemma vt (i : V) : (kind G i).t = 4-2*G.low i := rfl

lemma vv (i : V) : (kind G i).v = u G (some i) := by
  rw [Kind.v,twiceR,vx,uOrd]

lemma vf (i : V) : (kind G i).f (G.red i) = H G (some i) (some i) := by
  rw [Kind.f,vt,vd,vx,hDiag]; linarith [twiceR G i]

lemma vg (i : V) : (kind G i).g (G.loss i) = g G (some i) := (gOrd G i).symm

lemma diagT (i : V) : T G (some i) (some i) = 4-2*G.low i := by
  rw [Five.bOrd,G.loopless,ite_eq_left rfl]; ring

lemma diagD (i : V) : D G (some i) (some i) = d G i := by
  rw [ord,Five.zeroE,ite_eq_left rfl,zero_add]

lemma qRow (i : V) :
    G.q i = (-G.T 23-3)/2 + (kind G i).r - (if G.low i = 0 then 0 else 1) := by
  have t := G.row i
  have := twiceR G i
  rcases G.range_low rfl i with e|e|e <;> rw [e] at t ⊢ <;> norm_num at t ⊢ <;> omega

lemma TuRow (i : V) :
    z G + (4-2*G.low i)*u G (some i) +
      (∑ j ∈ J i, (2*G.A i j-1)*u G (some j)) =
        65*G.low i - 4*g G (some i) := by
  have h := congrFun (tu G) (some i)
  simp only [mulVec,dotProduct,Fintype.sum_option,Five.b0,one_mul,u0,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,kuu] at h
  rw [← add_sum_erase _ _ (mem_univ i),diagT] at h
  have e : (∑ j ∈ J i, T G (some i) (some j)*u G (some j)) =
      ∑ j ∈ J i, (2*G.A i j-1)*u G (some j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Five.bOrd,ite_eq_right (ne_of_mem_erase hj).symm,add_zero]
  rwa [e,← add_assoc] at h

lemma UTRow (i : V) :
    u G (some i) + (4-2*G.low i)*H G (some i) (some i) +
      (∑ j ∈ J i, ((2*G.A i j-1)*H G (some i) (some j)+4*G.E i j^2)) =
      65*d G i-4*(d G i^2+G.low i^2) := by
  have h := congrArg (fun M => M (some i) (some i)) (ht G)
  change (H G*T G) (some i) (some i) =
    65*D G (some i) (some i)-4*(D G*D G) (some i) (some i) at h
  rw [Matrix.mul_apply,Fintype.sum_option,Five.b1,mul_one,← add_sum_erase _ _ (mem_univ i),
    diagT,diagD,ddDiag,← add_sum_erase _ (fun j => G.E i j^2) (mem_univ i),Five.zeroE] at h
  have e (j) (hj : j ∈ J i) :
      H G (some i) (some j) * T G (some j) (some i) =
      (2*G.A i j-1) * H G (some i) (some j) := by
    rw [Five.bOrd,ite_eq_right (ne_of_mem_erase hj),add_zero,G.symm j i,mul_comm]
  rw [sum_congr rfl e] at h
  rw [sum_add_distrib,← mul_sum]
  change H G (some i) none + _ + _ = _
  linarith only [h]

lemma U1Row (i : V) :
    u G (some i) + H G (some i) (some i) + (∑ j ∈ J i, H G (some i) (some j)) =
      47*G.low i + (3-4*G.low i)*d G i + 3*G.w i - 4*G.loss i := by
  have h := rowH G i
  rw [Fintype.sum_option,← add_sum_erase _ _ (mem_univ i),← add_assoc] at h
  exact h

lemma UkRow (i : V) :
    3*u G (some i) + G.low i * H G (some i) (some i) +
      (∑ j ∈ J i, (H G (some i) (some j)*G.low j-G.E i j*u G (some j))) =
      z G*G.low i+d G i*u G (some i) := by
  have h := congrFun (uk G) (some i)
  simp only [mulVec,dotProduct,Fintype.sum_option,k0,kuu,u0,Five.d0,ord,add_mul,ite_mul,
    zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at h
  rw [sum_sub_distrib,sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),Five.zeroE]
  change 3*H G (some i) none + _ + _ = _
  linarith only [h]

lemma residualRow (i : V) :
    u G (some i)^2 + H G (some i) (some i)^2 - 65*(d G i^2+G.low i^2) +
      4*(d G i^3+(3+2*d G i)*G.low i^2+2*G.low i*G.loss i) +
      (∑ j ∈ J i, (H G (some i) (some j)^2-65*G.E i j^2+
        4*G.E i j^2*(2*d G i+d G j))) = -4*triangle G i := by
  have h := uSquare G (some i)
  rw [Fintype.sum_option,ddDiag,cubeDiag] at h
  have t (j) : 4*G.E i j^2*(2*d G i+d G j) = 4*((2*d G i+d G j)*G.E i j^2) := by ring
  simp only [t,sum_erase_eq_sub (mem_univ i),sum_add_distrib,sum_sub_distrib,← mul_sum,
    Five.zeroE,zero_pow (by decide : 2 ≠ 0),mul_zero]
  change H G (some i) none ^ 2 + _ - _ + _ + _ = _
  linarith only [h]

lemma triRow (i : V) : 0 ≤ triangle G i ∧
    triangle G i ≤ ∑ j ∈ J i, G.E i j^2*(2*(kind G j).r-G.E i j) := by
  simp only [twiceR,sum_erase_eq_sub (mem_univ i),Five.zeroE,zero_pow (by decide : 2 ≠ 0),
    zero_mul,sub_zero]
  exact triangular G i

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
