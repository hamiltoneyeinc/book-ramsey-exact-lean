module
public import LeapsInBounds.Proofs.BookRamsey915.Moments
public import LeapsInBounds.Proofs.BookRamsey915.Red

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def redMass := ∑ i, G.red i

theorem seven_red (t : G.T 23 = -7) : 8 ≤ G.redMass ∧ G.redMass % 6 = 2 := by
  have res : G.redMass % 6 = 2 := by
    have r := G.red_residue (by decide)
    norm_num [t] at r
    exact r
  have nn (i : V) (_ : i ∈ univ) : 0 ≤ G.red i := (G.row_bound i i).1
  have nz : (∑ i, G.red i) ≠ 0 := by unfold redMass at res; omega
  obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero nz
  have a : 2 ≤ G.red i := by
    have := nn i (mem_univ i)
    have := G.color (by decide) i
    omega
  obtain ⟨j,_,f⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, G.A i j * G.E i j) ≠ 0 from e)
  have ne : i ≠ j := by rintro rfl; simp [G.loopless] at f
  have b := single_le_sum (s := univ) (f := fun k => G.A j k * G.E j k)
    (fun k _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ i)
  change _ ≤ G.red j at b
  rw [G.symm j i,G.E_symm j i] at b
  have c := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := univ)
    (f := G.red) (subset_univ _) (fun k hk _ => nn k hk)
  rw [sum_pair ne] at c
  have pos := mul_nonneg (G.an i j) (G.E_nonneg i j)
  have parity := G.color (by decide) j
  unfold redMass at *
  omega

lemma sumSq : ∑ i, G.low i^2 = G.Q 23 := by simp [low,Q]

lemma double_count : G.Q 23 = - G.T 23 + 2*(Top.doubles G).card := by
  have e (i : V) : G.low i^2 = G.low i + (if G.low i = 2 then 2 else 0) := by
    rcases G.range_low rfl i with x|x|x <;> rw [x] <;> decide
  rw [← G.sumSq]
  simp only [e,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,G.low_sum,Top.doubles]
  norm_num; ring

def internalMass := ∑ i, G.low i * G.loss i

lemma internal_even : Even G.internalMass := by
  let f := fun i j => G.low i*(G.E i j * G.low j)
  let a := fun i j => if i < j then f i j else 0
  have e (i j) : f i j = a i j + a j i := by
    unfold a f
    rcases lt_trichotomy i j with x|x|x
    · simp [x,not_lt.mpr x.le]
    · subst j; simp [E]
    simp only [x,ite_true,not_lt.mpr x.le,ite_false,zero_add,G.E_symm j i]
    ring
  have eq : G.internalMass = ∑ i, ∑ j, f i j := by simp only [internalMass,loss,mass,f,mul_sum]
  rw [eq]
  simp only [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i)]
  exact Even.add_self _

lemma internal_cap :
    0 ≤ G.internalMass ∧ G.internalMass ≤ ∑ i, G.low i^2 * G.w i := by
  have nn (i) : 0 ≤ G.low i := by have := G.range_low rfl i; omega
  have e (i j : V) :
      2*(G.low i * (G.E i j*G.low j)) ≤ G.low i^2 * G.E i j + G.low j^2 * G.E j i := by
    rw [G.E_symm j i]
    nlinarith only [mul_nonneg (sq_nonneg (G.low i-G.low j)) (G.E_nonneg i j)]
  have b := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => e i j
  simp only [sum_add_distrib] at b
  rw [sum_comm (f := fun i j => G.low j^2 * G.E j i)] at b
  simp only [← mul_sum] at b
  unfold internalMass loss mass w
  exact ⟨sum_nonneg fun i _ => mul_nonneg (nn i)
    (sum_nonneg fun j _ => mul_nonneg (G.E_nonneg i j) (nn j)),by linarith only [b]⟩

lemma allCaps (i j : V) :
    G.w i % 2 = 0 ∧ G.red i % 2 = 0 ∧ 2*G.low i ≤ G.w i ∧
    G.w i ≤ 3-G.T 23-(if G.low i = 2 then 2 else 0) ∧
    0 ≤ G.E i j ∧ G.E i j ≤ G.w i ∧
    2*G.E i j ≤ G.w i + (if G.low i = 0 then 0 else if G.low i = 1 then 4 else 6) := by
  have o : Odd 9 := by decide
  have b := G.missed_weight rfl i i
  rw [G.loopless] at b
  have row := G.row i
  norm_num at row b
  have ub : G.w i ≤ 3-G.T 23-(if G.low i = 2 then 2 else 0) := by
    rcases G.range_low rfl i with e|e|e <;> rw [e] at row b ⊢ <;> norm_num at row b ⊢ <;> omega
  have f := G.endpoint j i
  rw [G.E_symm j i] at f
  refine ⟨(G.gap6_odd_deficit_parity o i).1,G.color o i,by have := G.levels rfl i; omega,
    ub,G.E_nonneg i j,by have := (G.row_bound i j).1; omega,?_⟩
  obtain ⟨c,x,z⟩ := G.forty_nine_clean rfl
  have a := G.clean_neighbourhood c x z i
  have left := single_le_sum (s := univ) (f := fun k => G.A c k * G.E i k)
    (fun k _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
  have right := single_le_sum (s := univ) (f := fun k => G.E i k-G.A c k * G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg _ _)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib] at right
  change _ ≤ G.w i - _ at right
  have t : G.x (2*↑(9:ℕ)+5) i = -G.low i := by simp [low]
  rw [t] at a
  rcases G.range_low rfl i with u|u|u <;> rcases G.zero_one c j with v|v <;>
    rcases G.zero_one c i with q|q <;> rw [u,q] at a <;> rw [u] <;> rw [v] at left right <;>
    norm_num at a left right ⊢ <;> omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
