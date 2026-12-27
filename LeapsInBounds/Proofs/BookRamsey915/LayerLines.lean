module
public import LeapsInBounds.Proofs.BookRamsey915.PackingBound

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

def lowN (s : Shape) (j : Axis) (r : ℤ) :=
  eight fun m => s.pop m*bit m j*(if wt m = r then 1 else 0)

def adjLine (s : Shape) (a b : ℤ) : Ledger where
  normal p := if p.r = a then -p.n s b else 0
  nn i j A _ _ := if i = a ∧ j = b then A else 0

def cnLine (s : Shape) (a b : ℤ) : Ledger where
  normal p := p.n s a*p.n s b-(if p.r = a ∧ a = b then 23 else 0)
  low j _ := lowN s j a*lowN s j b
  nn i j A e _ := if i = a ∧ j = b then e+5*A-13 else 0

lemma cnSum (a b : ℤ) :
    (∑ i, neighbors G i a*neighbors G i b) = ∑ v ∈ layer G a, ∑ w ∈ layer G b, G.A2 v w := by
  simp only [neighbors,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => by rw [G.symm i v]

lemma byLayer (r : ℤ) (f : V → ℤ) :
    (∑ i ∈ layer G r, f i) = ∑ i ∈ normals G, if radius G i = r then f i else 0 :=
  (layerSum G r f).symm

lemma rect (a b : ℤ) (f : V → V → ℤ) :
    (∑ i ∈ normals G, ∑ j ∈ normals G, if radius G i = a ∧ radius G j = b then f i j else 0) =
    ∑ i ∈ layer G a, ∑ j ∈ layer G b, f i j := by
  rw [byLayer]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : radius G i = a
  · simp only [h,true_and,ite_true]; exact layerSum G b _
  simp [h]

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma lowNeighbors (j : Axis) (r : ℤ) :
    neighbors G (L.atLow j) r = lowN s j r := by
  rw [L.neighborSlots,lowN]
  simp only [eight,L.lowSlots j 0 (by decide) (by decide),L.lowSlots j 1 (by decide) (by decide),
    L.lowSlots j 2 (by decide) (by decide),L.lowSlots j 3 (by decide) (by decide),
    L.lowSlots j 4 (by decide) (by decide),L.lowSlots j 5 (by decide) (by decide),
    L.lowSlots j 6 (by decide) (by decide),L.lowSlots j 7 (by decide) (by decide)]

lemma adjEval (a b : ℤ) (l : 0 ≤ b) (h : b ≤ 3) : Ledger.eval L (adjLine s a b) = 0 := by
  simp only [Ledger.eval,adjLine,sum_const_zero,add_zero,sides]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_erase_eq_sub hi,G.loopless,ite_self,sub_zero,L.starCount i hi b l h,← L.normalRad i hi]
  by_cases e : radius G i = a
  · simp only [e,true_and,ite_true,layerSum,neighbors,neg_add_cancel]
  simp [e]

lemma cnEval (a b : ℤ) (la : 0 ≤ a) (ha : a ≤ 3) (lb : 0 ≤ b) (hb : b ≤ 3) :
    Ledger.eval L (cnLine s a b) = 0 := by
  have n (v) (hv : v ∈ normals G) :
      (L.star v).n s a*(L.star v).n s b-(if (L.star v).r = a ∧ a = b then 23 else 0) =
      neighbors G v a*neighbors G v b-(if radius G v = a ∧ a = b then 23 else 0) := by
    rw [L.starCount v hv a la ha,L.starCount v hv b lb hb,L.normalRad v hv]
  have e (i) (hi : i ∈ normals G) :
      (∑ j ∈ (normals G).erase i,
        if radius G i = a ∧ radius G j = b then G.E i j+5*G.A i j-13 else 0) =
      (if radius G i = a ∧ a = b then 23 else 0)-
      (∑ j ∈ normals G, if radius G i = a ∧ radius G j = b then G.A2 i j else 0) := by
    have same : radius G i = a ∧ a = b ↔ radius G i = a ∧ radius G i = b := by omega
    rw [eq_sub_iff_add_eq,← sum_erase_add _ _ hi,← add_assoc,← sum_add_distrib]
    have z (j) (hj : j ∈ (normals G).erase i) :
        (if radius G i = a ∧ radius G j = b then G.E i j+5*G.A i j-13 else 0)+
        (if radius G i = a ∧ radius G j = b then G.A2 i j else 0) = 0 := by
      rw [common,normal G hi,normal G (mem_erase.mp hj).2,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
      split <;> ring
    rw [sum_eq_zero z,zero_add,common,normal G hi,ite_eq_left rfl,G.loopless,Five.zeroE]
    simp only [same]; norm_num
  have c := cnSum G a b
  rw [L.splitSum] at c
  simp only [L.lowNeighbors] at c
  simp only [Ledger.eval,cnLine,sum_const_zero,add_zero,sides]
  rw [sum_congr rfl n,sum_congr rfl e,sum_sub_distrib,sum_sub_distrib,rect]
  linarith only [c]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
