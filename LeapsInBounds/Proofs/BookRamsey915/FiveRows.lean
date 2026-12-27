module
public import LeapsInBounds.Proofs.BookRamsey915.Reduction

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "B" => BookGraph.borderedAdjacency (m := 9)
local notation "D" => BookGraph.borderedDeficit (m := 9)
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

lemma binary (t : G.T 23 = -5) (i : V) : G.low i = 0 ∨ G.low i = 1 := by
  unfold low
  have e := G.five_two_degrees rfl t i
  omega

lemma sumX (t : G.T 23 = -5) : ∑ i, G.low i = 5 := by
  rw [G.low_sum,show G.T (2*((9:ℕ):ℤ)+5) = -5 from t]; decide

lemma secondX (t : G.T 23 = -5) : G.Q 23 = 5 := by
  rw [← sumX G t]
  apply sum_congr rfl
  intro i _
  have := G.five_two_degrees rfl t i
  change G.x (2*((9:ℕ):ℤ)+5) i ^ 2 = _
  rcases this with e|e <;> simp only [low,e] <;> norm_num

lemma sumW (t : G.T 23 = -5) : ∑ i, G.w i = 132 := by
  have h := G.total_mass
  rw [show G.Q (2*((9:ℕ):ℤ)+5) = 5 from secondX G t] at h
  norm_num at h
  exact h

lemma degreeBox (t : G.T 23 = -5) (i : V) :
    0 ≤ G.low i ∧ G.low i < 2 ∧ 0 ≤ G.w i ∧ G.w i ≤ 8 ∧ G.w i % 2 = 0 ∧
      (G.w i = 0 → G.low i = 0) := by
  have a := G.missed_weight rfl i i
  have b := G.row i
  have c := G.levels rfl i
  have d := (G.gap6_odd_deficit_parity (by decide) i).1
  have e := G.w_nonneg i
  rw [G.loopless] at a
  norm_num at a b
  rcases binary G t i with x|x <;> rw [x] at a b <;> norm_num at a b <;> omega

lemma edgeCap (t : G.T 23 = -5) (i j : V) : 2*G.E i j ≤ G.w i + 4*G.low i := by
  obtain ⟨c,x,z⟩ := G.forty_nine_clean rfl
  have a := G.clean_neighbourhood c x z i
  have left := single_le_sum (s := univ) (f := fun k => G.A c k * G.E i k)
    (fun k _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
  have right := single_le_sum (s := univ) (f := fun k => G.E i k-G.A c k * G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg _ _)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib] at right
  change _ ≤ G.w i - _ at right
  unfold low
  rcases G.five_two_degrees rfl t i with u|u <;> rcases G.zero_one c j with v|v <;>
    rcases G.zero_one c i with q|q <;> rw [u,q] at a <;> rw [v] at left right <;>
    norm_num at a left right <;> omega

lemma dOrd (t : G.T 23 = -5) (i j : V) :
    D G (some i) (some j) = G.E i j + if i = j then 3*G.low i else 0 := by
  rw [(G.entries i j).2]
  unfold low
  rcases G.five_two_degrees rfl t i with h|h <;> rw [h] <;> split <;> ring

lemma dOff (t : G.T 23 = -5) (i j : I) (_ne : i ≠ j) : 0 ≤ D G i j := by
  cases i <;> cases j
  · exact (by decide : (0:ℤ) ≤ 3)
  · exact (degreeBox G t _).1
  · exact (degreeBox G t _).1
  · rename_i i j
    rw [dOrd G t]
    have := G.E_nonneg i j
    have := (degreeBox G t i).1
    split <;> omega

lemma dRows (t : G.T 23 = -5) (i : I) :
    (∑ j, D G i j) ≤ 12 ∧ (∑ j, D G i j) - 2*D G i i ≤ 8 := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    change 3 + (∑ j, G.low j) ≤ 12 ∧ 3 + (∑ j, G.low j) - 2*3 ≤ 8
    rw [sumX G t]; decide
  | some i =>
    simp only [dOrd G t,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
      show G.E i i = 0 by simp [E],show D G (some i) none = G.low i by rfl,show (∑ j, G.E i j) = G.w i by rfl]
    have := degreeBox G t i
    omega

private lemma energy_eq {m : ℕ} (G : BookGraph (4*m+13) m (m+6)) (size : m = 9) :
    ∑ i, G.rowEnergy i =
      9*(4*(m:ℤ)+13) - 18*G.T (2*m+5) - G.T (2*m+5)^2 + (4*(m:ℤ)+13-27)*G.Q (2*m+5) +
      4*(∑ i, G.low i^2*G.w i) - 4*(∑ i, G.low i*G.loss i) := by
  let f := fun j => G.low j^2
  have swap1 := G.swap G.low G.w
  have swap2 := G.swap G.low f
  have su (i) : G.act f i = G.U (2*(m:ℤ)+5) i := by simp [act,f,low,U]
  have qt : ∑ i, G.low i^2 = G.Q (2*(m:ℤ)+5) := by simp [low,Q]
  have step (i : Fin (4*m+13)) (_ : i ∈ univ) :
      G.rowEnergy i =
      (3+G.T (2*(m:ℤ)+5))*G.w i + (3*(4*(m:ℤ)+13)+18+G.T (2*(m:ℤ)+5)-4*G.Q (2*(m:ℤ)+5))*G.low i +
      ((4*(m:ℤ)+13)-18-G.T (2*(m:ℤ)+5))*G.low i^2 + 4*(G.low i^2*G.w i) - 4*(G.low i*G.loss i) +
      2*(G.w i*G.act G.low i) - 2*(G.low i*G.act G.w i) +
      2*(G.low i*G.act f i) - 2*(f i*G.act G.low i) := by
    obtain ⟨hb,ha,hh,hc,hl⟩ := G.constants
    have aw : 2*G.act G.w i =
        3*(4*(m:ℤ)+13)+12+(4*(m:ℤ)+13)*G.low i-9*G.low i^2+2*G.low i^3 + G.T (2*(m:ℤ)+5)-4*G.Q (2*(m:ℤ)+5)+
          2*G.U (2*(m:ℤ)+5) i - (7-2*G.low i)*G.w i - 4*G.loss i := by
      unfold act
      rw [G.two_Aw_identity (2*(m:ℤ)+5),hb,ha,hh,hc,hl,G.loss_eq]
      unfold low
      ring
    have row := G.row i
    rw [su i]
    change G.rowEnergy i = _ + 2*(G.w i*G.q i) - _ + _ - 2*(G.low i^2*G.q i)
    unfold rowEnergy
    rcases G.range_low size i with h|h|h <;> rw [h] at row aw ⊢
    all_goals nlinarith only [row,aw,congrArg (G.w i * ·) row]
  have r := sum_congr (s₁ := univ) rfl step
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,swap1,swap2] at r
  have W : ∑ i, G.w i = 3*((4*(m:ℤ)+13)-G.Q (2*(m:ℤ)+5)) := G.total_mass
  rw [W] at r
  linarith only [r]

lemma energy (t : G.T 23 = -5) :
    (∑ i, (G.w i^2 + 2*G.low i*G.w i)) + 4*(∑ i, G.low i*G.loss i) = 616 := by
  have eq := energy_eq G rfl
  norm_num at eq
  rw [t,secondX G t] at eq
  have e (i : V) : G.rowEnergy i =
      (G.w i^2 + 2*G.low i*G.w i) + 4*(G.low i^2*G.w i) := by
    unfold rowEnergy
    rcases binary G t i with u|u <;> rw [u] <;> ring
  simp only [e,sum_add_distrib,← mul_sum] at eq ⊢
  linarith only [eq]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
