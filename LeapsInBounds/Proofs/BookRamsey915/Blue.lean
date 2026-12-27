module
public import LeapsInBounds.Proofs.BookRamsey915.TopBounds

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

def blue (i j : V) := G.E i j-G.A i j*G.E i j
def other (i j : V) := if i ∈ layer G 3 ∨ j ∈ layer G 3 then 0 else blue G i j

lemma blueNN (i j : V) : 0 ≤ blue G i j := by
  rcases G.zero_one i j with x|x <;> simp [blue,x,G.E_nonneg]

lemma otherNN (i j : V) : 0 ≤ other G i j := by
  unfold other; split
  · exact le_rfl
  · exact blueNN G i j

lemma blueSym (i j : V) : blue G i j = blue G j i := by
  rw [blue,blue,G.symm i j,G.E_symm i j]

lemma otherSym (i j : V) : other G i j = other G j i := by
  simp only [other,blueSym G i j,or_comm]

lemma blueRow (i : V) : ∑ j, blue G i j = G.w i-G.red i := sum_sub_distrib (G.E i) (fun j => G.A i j * G.E i j)

lemma otherRow (i : V) (x : i ∉ layer G 3) :
    (∑ j, other G i j) = G.w i-G.red i-∑ j ∈ layer G 3, blue G i j := by
  have s : (∑ j ∈ layer G 3, blue G i j) = ∑ j, if j ∈ layer G 3 then blue G i j else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← blueRow,s,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by by_cases y : j ∈ layer G 3 <;> simp [x,y,other]

lemma twoBlue (i : V) : 2*(∑ j, other G i j) ≤ ∑ j, ∑ k, other G j k := by
  have b (j) (_ : j ∈ univ) :
      (if i = j then ∑ k, other G i k else 0)+other G i j ≤ ∑ k, other G j k := by
    by_cases h : i = j
    · subst j; simp [other,blue,Five.zeroE]
    rw [ite_eq_right h,zero_add,otherSym G i j]
    exact single_le_sum (fun k _ => otherNN G j k) (mem_univ i)
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,two_mul] using sum_le_sum b

namespace Label
variable {G} (L : Label G finalShape)

include L in
lemma blueTotal (R : G.redMass = 124) :
    ∑ i, ∑ j, blue G i j = 14 := by
  simp only [blueRow,sum_sub_distrib]
  have z : G.Q 23 = 3 := by
    have d : G.Q 23 = -G.T 23+2*doubles G := G.double_count
    rw [noDouble G L.roster.loss,L.roster.loss] at d; omega
  have w : (∑ i, G.w i) = 3*(49-G.Q 23) := G.total_mass
  unfold redMass at R; omega

include L in
lemma lastBlue {v w : V} (p : Pair G v w) (d : G.E v w = 2) (R : G.redMass = 124) :
    G.red v = 2 ∧ G.red w = 2 ∧ (∑ i, ∑ j, other G i j) = 2 := by
  let f (i j) := if i ∈ layer G 3 then blue G i j else 0
  let g (i j) := if i ∈ layer G 3 then f j i else 0
  have eq (i j) : blue G i j = other G i j + f i j + f j i - g i j := by
    by_cases x : i ∈ layer G 3 <;> by_cases y : j ∈ layer G 3 <;>
      simp [f,g,other,x,y,blueSym G j i]
  have r := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => eq i j
  simp only [sum_sub_distrib,sum_add_distrib] at r
  rw [L.blueTotal R,sum_comm (f := fun i j => f j i)] at r
  have h : (∑ i, ∑ j, f i j) = 12-G.red v-G.red w := by
    simp only [f,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [p.sum,blueRow,blueRow,layerW G p.first,layerW G p.second]; ring
  have a : (∑ i, ∑ j, g i j) = 4 := by
    simp only [g,f,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [p.sum,p.sum,p.sum,blueSym G w v]
    norm_num [blue,Five.zeroE,L.topTop p.first w p.second,d]
  have b := L.redPeak p
  have c := L.redPeak p.swap
  rw [G.E_symm] at c
  have n : 0 ≤ ∑ i, ∑ j, other G i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => otherNN G i j
  have odd : Odd (9:ℕ) := by decide
  have := G.color odd v
  have := G.color odd w
  omega

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
