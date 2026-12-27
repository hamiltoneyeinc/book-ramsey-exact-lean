module
public import LeapsInBounds.Proofs.BookRamsey915.Saturation

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma lowWeight (j : Axis) : G.w (L.atLow j) = 2*s.H j := by rw [← twiceR,L.lowKind]

include L in
lemma totalB : ∑ i, G.loss i = 2*(2*s.a+3) := by
  have e : ∑ i, G.loss i = ∑ i, G.low i*G.w i := by
    unfold loss mass w
    rw [sum_comm]
    simp only [← sum_mul]
    exact sum_congr rfl fun i _ => by simp_rw [G.E_symm _ i]; ring
  rw [e,L.sum,sum3,L.lowWeight,L.lowWeight,L.lowWeight]
  norm_num [Shape.H]; ring

include L in
lemma valueG (i : V) : g G (some i) = 6*G.low i+G.loss i := by
  rw [gOrd,d]
  rcases L.roster.triple.bit i with x|x <;> rw [x] <;> ring

include L in
lemma valueU (i : V) : u G (some i) = 2*G.q i+3*G.low i := by
  rw [uOrd,L.roster.triple.wt]
  rcases L.roster.triple.bit i with x|x <;> rw [x] <;> norm_num; ring

include L in
lemma totalG : ∑ i, g G (some i) = 18+2*(2*s.a+3) := by
  simp only [L.valueG,sum_add_distrib,← mul_sum,L.totalB,L.roster.triple.total]
  ring

include L in
lemma eq (i : V) (x : G.low i = 0) :
    G.act G.loss i = G.mass G.q i+6+2*s.a-6*(kind G i).r-G.loss i := by
  have t := congrFun (tg G) (some i)
  have f : G.Q 23 = 3 := by
    have e : G.Q 23 = -G.T 23+2*doubles G := G.double_count
    rw [noDouble G L.roster.loss,L.roster.loss] at e; omega
  have m (j) : T G (some i) (some j)*g G (some j) =
      12*(G.A i j*G.low j)+2*(G.A i j*G.loss j)-g G (some j)+
        (if i = j then 5*G.loss i else 0) := by
    rw [Five.bOrd,L.valueG,x]
    split
    next y => subst j; rw [x]; ring
    ring
  have d0 (j) : D G (some i) (some j)*u G (some j) =
      2*(G.E i j*G.q j)+3*(G.E i j*G.low j) := by
    rw [ord,d,x,L.valueU]
    split <;> ring
  simp only [mulVec,dotProduct,Fintype.sum_option,Five.b0,g0,f,Five.d0,x,zero_mul,zero_add,
    m,d0,sum_add_distrib,sum_sub_distrib,← mul_sum,L.totalG,sum_ite_eq,mem_univ,ite_true] at t
  change 1*(9+3) + (12*G.q i+2*G.act G.loss i-(18+2*(2*s.a+3))+5*G.loss i) =
    2*G.mass G.q i+3*G.loss i at t
  have h := qRow G i
  rw [x,L.roster.loss] at h
  norm_num at h
  linarith only [t,h]

lemma normalQ (v : V) : G.q v = wt (L.mask v) := by
  rw [L.roster.q,wt,L.mark,L.mark,L.mark]; rfl

lemma lowU (j : Axis) (v : V) (ne : L.atLow j ≠ v) :
    H G (some (L.atLow j)) (some v) =
      1+3*(2*G.A (L.atLow j) v-1)+(5-2*G.low v)*G.E (L.atLow j) v-
      2*s.H j+2*G.seen (L.atLow j) v := by
  rw [hOrd,Five.bOrd,ite_eq_right ne,L.lowWeight,d,L.low]; ring

lemma symmetry (i j : Axis) :
    G.seen (L.atLow i) (L.atLow j)-s.H i = G.seen (L.atLow j) (L.atLow i)-s.H j := by
  by_cases ne : i = j
  · rw [ne]
  have x := Five.symDB G (some (L.atLow i)) (some (L.atLow j))
  rw [← H,L.lowU i _ (L.distinct ne),L.lowU j _ (L.distinct (Ne.symm ne)),L.low,L.low,
    G.symm (L.atLow j) (L.atLow i),G.E_symm (L.atLow j) (L.atLow i)] at x
  linarith only [x]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
