module
public import LeapsInBounds.Proofs.BookRamsey915.Support

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix BasisData
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def left : ℝ :=
  if G.T 23 = -3 then 189/32 else if (doubles G).card = 0 then 5
    else if (doubles G).card ≤ 2 then 4 else 3

private lemma sumX (v : I → ℝ) (pos : ∀ i, 0 ≤ v i) :
    (∑ i, (G.low i:ℝ)*v (some i)) ≤
      (∑ i, v (some i)) + ∑ i ∈ doubles G, v (some i) := by
  unfold doubles
  rw [sum_filter,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rcases G.range_low rfl i with x|x|x <;> rw [x] <;> norm_num <;> linarith [pos (some i)]

theorem leftBound (i : I) : left G ^ 2 ≤ (joint G).t i ^ 2 := by
  obtain ⟨j,_,mx⟩ := exists_max_image univ (joint G).k univ_nonempty
  have high (l) := mx l (mem_univ _)
  let r := (joint G).k j
  have lo : 3 ≤ left G ∧ left G ≤ 189/32 := by unfold left; split_ifs <;> norm_num
  by_contra! h
  have small : 65-4*r < left G ^ 2 := by
    unfold r
    linarith only [h,high i,(joint G).value i]
  have lim (l) (e : (joint G).k l = (joint G).k j) : (joint G).t l < left G := by
    have d := (joint G).value l
    rw [e] at d
    change 4*r = _ at d
    nlinarith only [lo.1,small,d]
  have pr : 0 < r := by nlinarith only [small,lo.1,lo.2]
  obtain ⟨v,ev,one,pos,lt⟩ := (joint G).vector none
    (by rintro (_|a) e; · contradiction
        rw [aLeft]; norm_num)
    (comm G) (nonneg G) j high (left G) lim
  obtain ⟨s,x⟩ := rows G v one r ev
  have m : r-3 ≤ 2*((adj G *ᵥ v) none + 2) := by
    rw [← x,← s,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show G.low i ≤ 2 by have := G.range_low rfl i; omega)) (pos _)
  have w := sumX G v pos
  rw [s,x] at w
  unfold left at small lt
  split_ifs at small lt with a b c
  · linarith only [small,lt,atThree G a v one pos r pr ev]
  · rw [card_eq_zero.mp b,sum_empty] at w
    linarith only [small,lt,w]
  · have cap (u) (hu : u ∈ doubles G) : v (some u) ≤ 45/29 := by
      have z := atDouble G j high v one pos ev u (mem_filter.mp hu).2
      have ge : 21/8 < (adj G *ᵥ v) none := by linarith only [m,small]
      nlinarith only [z,ge]
    have l := sum_le_sum cap
    rw [sum_const,nsmul_eq_mul] at l
    have count : ((doubles G).card:ℝ) ≤ 2 := by exact_mod_cast c
    linarith only [small,lt,w,l,count]
  linarith only [small,lt,m]

private lemma radiusInt (i : I) :
    (∑ j, G.borderedDeficit i j) - 2*G.borderedDeficit i i ≤ 3-G.T 23 := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    change 3 + (∑ j, G.low j) - 2*3 ≤ 3-G.T 23
    rw [G.low_sum]; norm_num; omega
  | some i =>
    have d (k) : G.borderedDeficit (some i) (some k) =
        G.E i k - if i = k then G.low i^2 - 4*G.low i else 0 := by
      rw [(G.entries i k).2]
      unfold low
      split <;> ring
    simp only [d,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,show G.E i i = 0 by simp [E],
      show G.borderedDeficit (some i) none = G.low i by rfl,show (∑ j, G.E i j) = G.w i by rfl]
    have x := G.row i
    have l := G.missed_weight rfl i i
    rw [G.loopless] at l
    norm_num at x l
    rcases G.range_low rfl i with e|e|e <;> rw [e] at x l ⊢ <;> linarith only [x,l]

theorem rightBound (j : I) : (joint G).t j ^ 2 ≤ 65 + 4*(3-(G.T 23:ℝ)) := by
  let U := (joint G).U
  let K := defic G
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |U i j|) univ_nonempty
  have pos : 0 < |U i j| := by
    by_contra! h
    have nz (l) : U l j = 0 := abs_nonpos_iff.mp ((mx l (mem_univ _)).trans h)
    have e := (joint G).cols j j
    change ∑ l, U l j * U l j = _ at e
    simp [nz] at e
  have pt (l) (_ : l ∈ univ) :
      |K i l * U l j - (if i = l then K i i * U i j else 0)| ≤
      (K i l - (if i = l then K i i else 0)) * |U i j| := by
    by_cases e : i = l
    · subst l; simp
    simp only [ite_eq_right e,sub_zero,abs_mul,abs_of_nonneg (show 0 ≤ K i l from nonneg G i l)]
    exact mul_le_mul_of_nonneg_left (mx l (mem_univ _)) (nonneg G i l)
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)
  rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),← sum_mul,sum_sub_distrib,
    sum_ite_eq,ite_eq_left (mem_univ i)] at b
  change |(defic G * (joint G).U) i j - K i i * (joint G).U i j| ≤ _ at b
  rw [(joint G).ku,mul_comm (K i i),← mul_sub,abs_mul,mul_comm |(joint G).U i j|] at b
  have r := abs_le.mp (le_of_mul_le_mul_right b pos)
  have a : (∑ l, K i l) - 2*K i i ≤ 3-(G.T 23:ℝ) := by
    simp only [K,defic,Matrix.map_apply,Int.coe_castRingHom]
    exact_mod_cast radiusInt G i
  linarith only [r.1,a,(joint G).value j]

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
