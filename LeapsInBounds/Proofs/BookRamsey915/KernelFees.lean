module
public import LeapsInBounds.Proofs.BookRamsey915.KernelRows

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

noncomputable section
open Matrix BookGraph.Top
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "K" => kernelSet G
local notation "C" => G.cleans
local notation "J" => (fun i : V => univ.erase i)

lemma kerSq (j : I) (hj : j ∈ K) : (joint G).t j^2 = 65 := by
  have d := (joint G).value j
  rw [(mem_filter.mp hj).2] at d
  linarith

lemma unsigned (i : I) (hi : exterior G i) :
    (G.cleans.card:ℝ) ≤ 65*∑ j ∈ K, Top.mass G i j := by
  have a := cleanCross G i hi 0 1
  have b := cleanSquare G i hi 1 0
  norm_num at a b
  have p := sum_nonneg (s := K) fun j _ => sq_nonneg (65*(joint G).U i j-(joint G).t j*cleanVec G i j)
  have e (j) (hj : j ∈ K) : (65*(joint G).U i j-(joint G).t j*cleanVec G i j)^2 =
      4225*Top.mass G i j-130*((joint G).t j*(joint G).U i j*cleanVec G i j)+65*cleanVec G i j^2 := by
    unfold Top.mass
    rw [sub_sq,mul_pow ((joint G).t j),kerSq G j hj]
    ring
  rw [sum_congr rfl e,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at p
  linarith only [a,b,p]

def signed (i : I) (s : ℝ) :=
  ∑ j ∈ K, (129+16*s*(joint G).t j)*Top.mass G i j

def divisor (c s : ℤ) := 129+64*s+16*(c-1)

theorem signedLower (i : I) (hi : exterior G i) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    256*(G.cleans.card:ℝ) ≤ (divisor G.cleans.card s:ℝ)*signed G i s := by
  let d : ℝ := divisor G.cleans.card s
  let w : ℝ := 16*s
  have wd : d = 129+4*w+|w| *((G.cleans.card:ℝ)-1) := by
    unfold d w divisor
    rcases hs with rfl|rfl <;> norm_num
  have dp : 0 < d := by
    unfold d divisor
    rcases hs with rfl|rfl <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) G.cleans.card]
  have ww : w^2 = 256 := by unfold w; rcases hs with rfl|rfl <;> norm_num
  have e (j) (hj : j ∈ K) : 0 ≤ (129+w*(joint G).t j)*(d*(joint G).U i j-w*cleanVec G i j)^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    have h : (w*(joint G).t j)^2 = 256*65 := by rw [mul_pow,ww,kerSq G j hj]
    nlinarith only [h,sq_nonneg (129+w*(joint G).t j)]
  have m (j) (_ : j ∈ K) : (129+w*(joint G).t j)*(d*(joint G).U i j-w*cleanVec G i j)^2 =
      d^2*((129+w*(joint G).t j)*Top.mass G i j)-
      2*d*w*((129+w*(joint G).t j)*(joint G).U i j*cleanVec G i j)+256*((129+w*(joint G).t j)*cleanVec G i j^2) := by
    unfold Top.mass
    rw [sub_sq,mul_pow w,ww]
    ring
  have a := cleanCross G i hi 129 w
  have b := cleanSquare G i hi 129 w
  rw [← wd] at b
  have p := sum_nonneg e
  rw [sum_congr rfl m,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,a] at p
  have t : 2*d*w*(G.cleans.card*w) = 512*d*G.cleans.card := by
    rw [show 2*d*w*(G.cleans.card*w) = 2*d*G.cleans.card*w^2 by ring,ww]; ring
  rw [t] at p
  change 256*(G.cleans.card:ℝ) ≤ d*∑ j ∈ K, (129+w*(joint G).t j)*Top.mass G i j
  apply le_of_mul_le_mul_left _ dp
  linarith only [p,b]

def rounded (c n s : ℤ) := 256*c*n / divisor c s

theorem signedSum (L : Finset I) (a : ∀ i ∈ L, exterior G i)
    (s : ℤ) (hs : s = -1 ∨ s = 1) :
    (rounded G.cleans.card L.card s:ℝ) ≤ ∑ i ∈ L, signed G i s := by
  have p : 0 < divisor G.cleans.card s := by unfold divisor; omega
  have v := sum_le_sum (s := L) fun i hi => signedLower G i (a i hi) s hs
  rw [sum_const,nsmul_eq_mul,← mul_sum] at v
  have b : divisor G.cleans.card s*rounded G.cleans.card L.card s ≤ 256*G.cleans.card*L.card := by
    unfold rounded
    rw [mul_comm]
    exact Int.ediv_mul_le _ p.ne'
  have e := (Int.cast_le (R := ℝ)).mpr b
  push_cast at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < divisor G.cleans.card s by exact_mod_cast p)
  linarith only [v,e]

end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
