module
public import LeapsInBounds.Proofs.BookRamsey915.Three

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Three

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix BookGraph.Top

private def weight : I → ℤ
  | none => 100
  | some i => if i ∈ pop G 0 6 then 125 else if G.low i = 1 then 101 else 100

private lemma size (i) : 100 ≤ weight G i ∧ weight G i ≤ 125 := by
  cases i with
  | none => norm_num [weight]
  | some i => simp only [weight]; split_ifs <;> decide

private lemma topRow (few : count G 0 6 ≤ 2) (i : V) (top : i ∈ pop G 0 6) :
    (∑ j, G.E i j * weight G (some j)) ≤ 678 := by
  have xi := (mem_filter.mp top).2
  have x := xi.1
  have w := xi.2
  have small : ((pop G 0 6).erase i).card ≤ 1 := by
    unfold count at few
    rw [card_erase_of_mem top]; omega
  have e (j : V) (_ : j ∈ univ) :
      G.E i j * weight G (some j) ≤ 101*G.E i j +
        (if j ∈ (pop G 0 6).erase i then 72 else 0) := by
    by_cases ne : j = i
    · subst j; simp [Five.zeroE]
    have b := G.allCaps i j
    rw [x] at b
    simp only [ite_true] at b
    have := G.E_nonneg i j
    by_cases v : j ∈ pop G 0 6
    · rw [ite_eq_left (mem_erase.mpr ⟨ne,v⟩),show weight G (some j) = 125 by simp [weight,v]]
      omega
    rw [ite_eq_right (show j ∉ (pop G 0 6).erase i from fun h => v (mem_erase.mp h).2)]
    simp only [weight,v,ite_false]
    split <;> omega
  have s := sum_le_sum e
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,show (∑ j, G.E i j) = 6 from w] at s
  omega

private lemma cap (t : G.T 23 = -3) (few : count G 0 6 ≤ 2) (i : I) :
    100 * ((∑ j, G.borderedDeficit i j * weight G j) -
      2*G.borderedDeficit i i * weight G i) ≤ 543 * weight G i := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
    have e (j : V) (_ : j ∈ univ) :
        G.borderedDeficit none (some j) * weight G (some j) ≤ 125*G.low j := by
      rw [Five.d1,mul_comm]
      exact mul_le_mul_of_nonneg_right (size G _).2 (H.nn _)
    have h := sum_le_sum e
    rw [← mul_sum,H.total] at h
    rw [show G.borderedDeficit none none = 3 by rfl,show weight G none = 100 by rfl]
    omega
  | some i =>
    have e (j) : G.borderedDeficit (some i) (some j)*weight G (some j) =
        G.E i j * weight G (some j) +
        (if i = j then Border.d G i * weight G (some i) else 0) := by
      rw [Border.ord]
      split <;> subst_vars <;> ring
    simp only [e]
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,Five.d0,
      show weight G none = 100 by rfl,Border.ord,Five.zeroE,zero_add]
    have b := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (size G (some j)).2 (G.E_nonneg i j)
    rw [← sum_mul,show (∑ j, G.E i j) = G.w i by rfl] at b
    unfold Border.d
    by_cases hi : i ∈ pop G 0 6
    · have h := topRow G few i hi
      have x := (mem_filter.mp hi).2.1
      rw [x,show weight G (some i) = 125 by simp [weight,hi]]
      linarith only [h]
    have m : weight G (some i) = if G.low i = 1 then 101 else 100 := by simp [weight,hi]
    rw [m]
    rcases types G t i with ⟨x,a⟩|⟨x,a⟩
    · have z : G.w i ≠ 6 := fun h => hi (mem_filter.mpr ⟨mem_univ _,x,h⟩)
      rw [x]; norm_num; omega
    rw [x]; norm_num; omega

private lemma weighted {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (K : Matrix κ κ ℝ) (v w : κ → ℝ) (r : ℝ)
    (nn : ∀ i j, 0 ≤ K i j) (pos : ∀ i, 0 < w i) (nz : ∑ i, v i*v i = 1)
    (ev : ∀ i, (K *ᵥ v) i = r*v i)
    (bd : ∀ i, 100*((∑ j, K i j*w j) - 2*K i i*w i) ≤ 543*w i) :
    -543 ≤ 100*r := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |v i|/w i) univ_nonempty
  have h : 0 < |v i|/w i := by
    by_contra! a
    have z (l) : v l = 0 := by
      have z := (div_le_iff₀ (pos l)).mp ((mx l (mem_univ _)).trans a)
      rw [zero_mul] at z
      exact abs_nonpos_iff.mp z
    simp [z] at nz
  let c := |v i|/w i
  have e : c*w i = |v i| := div_mul_cancel₀ _ (pos i).ne'
  have p (j : κ) (_ : j ∈ univ) :
      |K i j*v j - (if i = j then K i i*v i else 0)| ≤
        c*(K i j*w j - (if i = j then K i i*w i else 0)) := by
    by_cases a : i = j
    · subst j; simp
    rw [ite_eq_right a,ite_eq_right a,sub_zero,sub_zero,abs_mul,abs_of_nonneg (nn i j),
      mul_left_comm c]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (pos j)).mp (mx j (mem_univ _))) (nn _ _)
  have a := (abs_sum_le_sum_abs _ _).trans (sum_le_sum p)
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),← mul_sum,sum_sub_distrib,
    sum_ite_eq,ite_eq_left (mem_univ i)] at a
  change |(K *ᵥ v) i - _| ≤ _ at a
  rw [ev,← sub_mul,abs_mul,← e,← mul_assoc,mul_comm _ c,mul_assoc] at a
  have b := le_of_mul_le_mul_left a (show 0 < c from h)
  rw [← abs_of_pos (pos i),← abs_mul] at b
  rw [abs_of_pos (pos i)] at b
  have l := (abs_le.mp b).1
  apply le_of_mul_le_mul_right _ (pos i)
  linarith only [l,bd i]

theorem tightBound (t : G.T 23 = -3) (few : count G 0 6 ≤ 2) (j : I) :
    32^2 * (joint G).t j ^ 2 ≤ 298^2 := by
  let v := fun i => (joint G).U i j
  let w := fun i => (weight G i:ℝ)
  have a : ∑ i, v i*v i = 1 := by unfold v; rw [(joint G).cols,ite_eq_left rfl]
  have e (i) : (defic G *ᵥ v) i = (joint G).k j * v i := by
    rw [mul_comm ((joint G).k j)]
    exact (joint G).ku i j
  have b (i) : 100*((∑ l, defic G i l*w l)-2*defic G i i*w i) ≤ 543*w i := by
    simp only [w,defic,Matrix.map_apply,Int.coe_castRingHom]
    exact_mod_cast cap G t few i
  have r := weighted _ v w _ (Top.nonneg G)
    (fun i => by unfold w; exact_mod_cast (show 0 < weight G i by have := size G i; omega)) a e b
  linarith only [r,(joint G).value j]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Three
