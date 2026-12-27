module
public import LeapsInBounds.Proofs.BookRamsey915.MomentScore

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

def bill (w : Weights) (i : V) :=
  vertex w (-G.T 23) (doubles G) (kind G i) (G.loss i) (G.red i) +
    ∑ j ∈ J i, directed w (kind G i) (kind G j) (G.A i j) (G.E i j) (H G (some i) (some j))

def constantPart (p : Moments) :=
  p.a-2*p.b+3*p.c+p.d*z G+p.e*(9+G.Q 23)+p.f*(3*z G)+p.g*(z G^2)+
  p.h*(z G*(9+G.Q 23))+p.i*(9+G.Q 23)^2

def share (p : Moments) (i : V) := constantPart G p + 49*(p.f*(G.low i*u G (some i))+
  p.g*u G (some i)^2+p.h*(u G (some i)*g G (some i))+p.i*g G (some i)^2)

def third := 27 + 9 * (-G.T 23) + 22*doubles G

def normPart (i : V) := 4*(9+G.Q 23)^2+3*z G^2-65*third G +
  49*(4*g G (some i)^2+z G*G.low i*u G (some i)+
    u G (some i)*(D G *ᵥ u G) (some i)-65*G.low i*G.loss i)

def energyPart (i : V) :=
  49*(u G (some i)^2+4*G.low i*G.loss i)+z G^2+4*third G-65*(9+G.Q 23)

def clean (i : V) : ℤ := if i ∈ G.cleans then 49 else 0

def credit (w : Weights) (i : V) :=
  w.norm*normPart G i + w.energy*energyPart G i +
  w.low*(49*G.low i+G.T 23) + w.mass*(49*G.w i-3*(49-G.Q 23)) +
  w.doubles*((if G.low i = 2 then 49 else 0)-doubles G) +
  w.cleanCap*(14-clean G i) + w.cleanLow*(2*clean G i+52+G.T 23-3*G.Q 23) +
  w.cleanPos*(clean G i-1) + w.redmin*(49*G.red i-8) - w.rmax*G.red i +
  w.t2*(49*(8000*G.red i+1982*(D G*D G) (some i) (some i))+1982*12-1194000)

lemma countSum (a : Row) :
    (∑ j, a.count (G.low j)) = a.n0*(49+G.T 23+doubles G)+
      a.n1*(-G.T 23-2*doubles G)+a.n2*doubles G := by
  have e (j) : a.count (G.low j) = a.n0 + (a.n1-a.n0)*G.low j +
      (if G.low j = 2 then a.n0-2*a.n1+a.n2 else 0) := by
    unfold Row.count
    rcases G.range_low rfl j with x|x|x <;> rw [x] <;> norm_num; ring
  simp only [e,sum_add_distrib,← mul_sum,G.low_sum,← sum_filter,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,doubles,Top.doubles]
  push_cast; ring

lemma du (i : V) : (D G *ᵥ u G) (some i) =
    G.low i*z G + d G i*u G (some i) + ∑ j, G.E i j*u G (some j) := by
  simp only [mulVec,dotProduct,Fintype.sum_option,Five.d0,u0,ord,add_mul,ite_mul,zero_mul,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  ring

lemma clean_eq (i : V) :
    (if G.low i = 0 ∧ (kind G i).r = 0 then (49:ℤ) else 0) = clean G i := by
  have := twiceR G i
  simp only [clean,cleans,mem_filter,mem_univ,true_and]
  unfold low
  split_ifs <;> omega

lemma bill_bound (w : Weights) (i : V)
    (hi : (w.localPoly (kind G i)).h = 0) (ii : (w.localPoly (kind G i)).i = 0) :
    credit G w i ≤ bill G w i + score G (w.localPoly (kind G i)) (some i) +
      share G w.border i := by
  let a := w.row (kind G i)
  have st := congrArg (a.tu * ·) (TuRow G i)
  have su := congrArg (a.ut * ·) (UTRow G i)
  have sv := congrArg (a.u1 * ·) (U1Row G i)
  have sw := congrArg (a.uk * ·) (UkRow G i)
  have sr := congrArg (fun r : ℤ => ((a.qmax:ℤ)-a.qmin)*r) (residualRow G i)
  have sl := mul_nonneg (Int.natCast_nonneg a.qmin) (triRow G i).1
  have sh := mul_le_mul_of_nonneg_left (triRow G i).2 (Int.natCast_nonneg a.qmax)
  have eq : -G.T 23 + 2*doubles G = G.Q 23 := G.double_count.symm
  have diag := scoreOrd G _ i hi ii
  have x : (∑ j ∈ J i, G.A i j) = 23-G.low i := by
    rw [sum_erase_eq_sub (mem_univ i),G.loopless,sub_zero]
    exact G.degree i
  have y : (∑ j ∈ J i, G.A i j*G.low j) =
      (-G.T 23-3)/2+(kind G i).r-(if G.low i = 0 then 0 else 1) := by
    rw [sum_erase_eq_sub (mem_univ i),G.loopless,zero_mul,sub_zero,← qRow]; rfl
  have t : (∑ j ∈ J i, G.E i j) = G.w i := by
    rw [sum_erase_eq_sub (mem_univ i),Five.zeroE,sub_zero]; rfl
  have m : (∑ j ∈ J i, G.E i j*G.low j) = G.loss i := by
    rw [sum_erase_eq_sub (mem_univ i),Five.zeroE,zero_mul,sub_zero]; rfl
  have r : (∑ j ∈ J i, G.A i j*G.E i j) = G.red i := by
    rw [sum_erase_eq_sub (mem_univ i),Five.zeroE,mul_zero,sub_zero]; rfl
  have cn (v : Row) : (∑ j ∈ J i, v.count (G.low j)) =
      v.n0*(49+G.T 23+doubles G)+v.n1*(-G.T 23-2*doubles G)+v.n2*doubles G-v.count (G.low i) :=
    by rw [sum_erase_eq_sub (mem_univ i),countSum]
  have z1 : 98*(kind G i).r = 49*G.w i := by linarith [twiceR G i]
  have z2 : 6*(kind G i).r = 3*G.w i := by linarith [twiceR G i]
  have z3 : (∑ j ∈ J i, G.E i j*u G (some j)) = ∑ j, G.E i j*u G (some j) := by
    rw [sum_erase_eq_sub (mem_univ i),Five.zeroE,zero_mul,sub_zero]
  have z4 : (∑ j ∈ J i, G.E i j^2) = ∑ j, G.E i j^2 := by
    rw [sum_erase_eq_sub (mem_univ i),Five.zeroE]; norm_num
  have z5 (j : V) : 49*u G (some i)*G.E i j*u G (some j) =
      49*u G (some i)*(G.E i j*u G (some j)) := mul_assoc _ _ _
  have z6 (j : V) : 4*G.E i j^2*(G.w j-G.E i j) =
      4*(G.E i j^2*(G.w j-G.E i j)) := mul_assoc _ _ _
  have card : ((J i).card:ℤ) = 48 := by simp [card_erase_of_mem]
  unfold a at st su sv sw sr sl sh
  rw [diag]
  simp only [bill,vertex,directed,credit,energyPart,normPart,share,constantPart,du,ddDiag,
    Kind.m,Kind.cube,vd,vx,vt,vv,vf,vg,eq,← clean_eq G i,z1,z2,twiceR,third,z,
    sum_add_distrib,sum_sub_distrib,← mul_sum,x,y,t,m,r,cn,z3,z4,z5,z6,sum_const,card,
    nsmul_eq_mul] at st su sv sw sr sh ⊢
  linear_combination (norm := ring_nf) 4*sl + 4*sh - st - su - sv - sw - sr
  rcases G.range_low rfl i with x|x|x <;> by_cases y : (kind G i).r = 0 <;>
    norm_num [x,y]
  ring_nf
  exact le_rfl

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
