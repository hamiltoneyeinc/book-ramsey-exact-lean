module
public import LeapsInBounds.Proofs.BookRamsey915.FiveTraces
public import LeapsInBounds.Proofs.BookRamsey915.FiveSpectral
public import LeapsInBounds.Proofs.BookRamsey915.FiveTable

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

namespace Five
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "B" => BookGraph.borderedAdjacency (m := 9)
local notation "D" => BookGraph.borderedDeficit (m := 9)
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

private lemma limits (t : G.T 23 = -5) (i j : V) (ne : i ≠ j) :
    start (G.low i) (G.w i) (G.low j) (G.E i j) (G.A i j) ≤ mixed G i j ∧
    mixed G i j ≤ stop (G.low i) (G.w i) (G.low j) (G.E i j) (G.A i j) := by
  rw [mixedOff G t i j ne]
  have e := G.endpoint j i
  rw [G.E_symm j i] at e
  have b := (G.row_bound i j).1
  unfold stop start
  omega

private def term (d : Dual) (i j : V) := G.E i j *
  charge d (G.low i) (G.w i) (G.low j) (G.E i j) (G.A i j) (mixed G i j)

private lemma nonneg (t : G.T 23 = -5) (d : Dual) (h : test d = true) :
    0 ≤ ∑ i, ∑ j, term G d i j := by
  have pair (i j : V) : 0 ≤ term G d i j + term G d j i := by
    unfold term
    rw [G.symm j i,G.E_symm j i,show mixed G j i = mixed G i j from symDB G _ _,← mul_add]
    rcases (G.E_nonneg i j).eq_or_lt with e|e
    · rw [← e,zero_mul]
    have ne : i ≠ j := by rintro rfl; rw [zeroE] at e; omega
    have a := degreeBox G t i
    have b := degreeBox G t j
    have c := edgeCap G t i j
    have f := edgeCap G t j i
    have k := G.endpoint i j
    have l := G.endpoint j i
    have m := (G.row_bound i j).1
    have n := (G.row_bound j i).1
    rw [G.E_symm j i] at l f
    have r := limits G t i j ne
    have s := limits G t j i ne.symm
    rw [G.symm j i,G.E_symm j i,show mixed G j i = mixed G i j from symDB G _ _] at s
    exact mul_nonneg e.le (edge_ok h _ _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (G.zero_one i j) ⟨r.1,s.1,r.2,s.2⟩)
  have lowerBound := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib] at lowerBound
  rw [sum_comm (f := fun i j => term G d j i)] at lowerBound
  omega

private lemma term_eq (d : Dual) (i : V) :
    (∑ j, term G d i j) =
    d.p.d*(2*G.red i) + d.p.e*squareRow G i +
    d.p.f*((∑ j, G.E i j*mixed G i j) + 6*(G.low i*G.red i)) +
    d.p.g*(3*(G.low i*G.loss i) + 9*(G.low i*squareRow G i) +
      (∑ j, G.E i j^2*(G.w i-G.E i j))) -
    d.h*(4*(G.low i*G.loss i)) - G.w i*d.pay (G.low i) (G.w i) := by
  unfold red seen act squareRow loss mass w
  simp only [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold term charge w; ring

private lemma vertex (t : G.T 23 = -5) (d : Dual) (h : test d = true) :
    d.h*(∑ i, (G.w i^2 + 2*G.low i*G.w i)) + d.c*49 + d.l*5 + d.m*132 ≤
      (∑ i, G.w i*d.pay (G.low i) (G.w i)) - d.p.f*(∑ i, G.low i*G.w i) := by
  have a (i : V) (_ : i ∈ univ) : rowTest d (G.low i) (G.w i) := by
    have e := degreeBox G t i
    exact (row_ok h _ _ ⟨e.1,e.2.1⟩ e.2.2).2
  unfold rowTest at a
  have b := sum_le_sum a
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sumX G t,sumW G t] at b ⊢
  norm_num at b
  linarith only [b]

theorem dualBound (t : G.T 23 = -5) (d : Dual) (h : test d = true) :
    total d ≤ score d.p (B G) (D G) := by
  have a := nonneg G t d h
  simp only [term_eq,sum_sub_distrib,sum_add_distrib,← mul_sum] at a
  have b := vertex G t d h
  have c := congrArg (d.h * ·) (energy G t)
  have s := (row_ok h 0 0 (by decide) (by decide)).1
  have f := mul_le_mul_of_nonpos_left (trDDD G t) s
  unfold score total
  rw [trB G t,trD G t,trDB G t,trDD G t,trDBD G t]
  linarith only [a,b,c,f]

end Five
open Five
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))


theorem exclude_five (t : G.T 23 = -5) : False := by
  obtain ⟨z,h⟩ := integerSignature G (dOff G t) (dRows G t)
  have l := (dualBound G t lo lo_ok).trans (h lo.p lower_valid)
  have r := (dualBound G t hi hi_ok).trans (h hi.p upperPoly_valid)
  norm_num [total,lo,hi,lower,upperPoly] at l r
  omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
