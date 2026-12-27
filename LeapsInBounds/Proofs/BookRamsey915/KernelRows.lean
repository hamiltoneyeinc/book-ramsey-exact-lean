module
public import LeapsInBounds.Proofs.BookRamsey915.ThreeRound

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

def cleanVec (i j : I) := ∑ a ∈ C, adj G i (some a) * (joint G).U (some a) j

def exterior (i : I) := ∀ a ∈ C, i ≠ some a

lemma off_bit (i : I) (a : V) (ne : i ≠ some a) :
    adj G i (some a) = 1 ∨ adj G i (some a) = -1 := by
  cases i with
  | none => exact Or.inl (aLeft G a)
  | some i =>
    rw [off G i a (by simpa using ne)]
    rcases G.zero_one i a with e|e <;> norm_num [e]

lemma cleanKind {a : V} (ha : a ∈ C) : kind G a = ⟨0,0⟩ := by
  obtain ⟨x,w⟩ := (mem_filter.mp ha).2
  change G.x 23 a = 0 at x
  simp [kind,low,x,w]

lemma kernelRow (i : I) (a : V) (ha : a ∈ C) (v w : ℝ) :
    (∑ j ∈ K, (v+w*(joint G).t j)*(joint G).U i j*(joint G).U (some a) j) =
    (if i = some a then v else 0)+w*adj G i (some a) := by
  have act : (∑ j, ((joint G).U i j*(joint G).t j)*(joint G).U (some a) j) = adj G i (some a) := by
    simp_rw [← (joint G).tu,Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,← mul_sum,(joint G).rows,mul_ite,mul_one,mul_zero]
    simp
  rw [sum_subset (subset_univ K) (f := fun j => (v+w*(joint G).t j)*(joint G).U i j*(joint G).U (some a) j)
      (by
        intro j _ nj
        have z : (joint G).U (some a) j = 0 := by
          by_contra x
          exact nj (mem_filter.mpr ⟨mem_univ _,cleanSupport G a (cleanKind G ha) j
            (by unfold Top.mass; exact pow_ne_zero _ x)⟩)
        rw [z,mul_zero])]
  have e (j : I) : (v+w*(joint G).t j)*(joint G).U i j*(joint G).U (some a) j =
      v*((joint G).U i j*(joint G).U (some a) j)+w*((joint G).U i j*(joint G).t j*(joint G).U (some a) j) := by ring
  simp only [e,sum_add_distrib,← mul_sum,act,(joint G).rows]
  simp [mul_ite]

lemma cleanPair (i l : I) (v w : ℝ) :
    (∑ j ∈ K, (v+w*(joint G).t j)*(joint G).U l j*cleanVec G i j) =
      ∑ a ∈ C, adj G i (some a) *
        ((if l = some a then v else 0)+w*adj G l (some a)) := by
  unfold cleanVec
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← kernelRow G l a ha v w,mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma cleanCross (i : I) (hi : exterior G i) (v w : ℝ) :
    (∑ j ∈ K, (v+w*(joint G).t j)*(joint G).U i j*cleanVec G i j) = G.cleans.card*w := by
  rw [cleanPair]
  have e (a) (ha : a ∈ C) :
      adj G i (some a)*((if i = some a then v else 0)+w*adj G i (some a)) = w := by
    rw [ite_eq_right (hi a ha)]
    rcases off_bit G i a (hi a ha) with s|s <;> rw [s] <;> ring
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul]

lemma cleanSquare (i : I) (hi : exterior G i) (v w : ℝ) :
    (∑ j ∈ K, (v+w*(joint G).t j)*cleanVec G i j^2) ≤
      G.cleans.card*(v+4*w+|w| *((G.cleans.card:ℝ)-1)) := by
  have each (a) (ha : a ∈ C) :
      adj G i (some a)*(∑ j ∈ K, (v+w*(joint G).t j)*(joint G).U (some a) j*cleanVec G i j) ≤
        v+4*w+|w| *((G.cleans.card:ℝ)-1) := by
    rw [cleanPair,mul_sum]
    have bound (b) (hb : b ∈ C) :
        adj G i (some a)*(adj G i (some b)*
          ((if some a = some b then v else 0)+w*adj G (some a) (some b))) ≤
        (if a = b then v+4*w-|w| else 0)+|w| := by
      by_cases h : a = b
      · subst b
        have z : adj G (some a) (some a) = 4 := by
          change (G.borderedAdjacency (some a) (some a):ℝ) = 4
          have d : G.low a = 0 := congrArg Kind.x (cleanKind G ha)
          norm_num [diagT,d]
        rcases off_bit G i a (hi a ha) with q|q <;> simp only [ite_true,q,z] <;> linarith
      rcases off_bit G i a (hi a ha) with u|u <;>
        rcases off_bit G i b (hi b hb) with m|m <;>
        rcases off_bit G (some a) b (by simpa using h) with e|e <;>
        simp only [Option.some.injEq,ite_eq_right h,u,m,e] <;>
        linarith [le_abs_self w,neg_le_abs w]
    have x := sum_le_sum bound
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left ha,sum_const,nsmul_eq_mul] at x
    linarith only [x]
  have r := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at r
  refine le_trans (le_of_eq ?_) r
  simp only [mul_sum]
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun j _ => ?_
  rw [show (v+w*(joint G).t j)*cleanVec G i j^2 =
    (∑ a ∈ C, adj G i (some a)*(joint G).U (some a) j)*((v+w*(joint G).t j)*cleanVec G i j) by
      unfold cleanVec; ring,sum_mul]
  exact sum_congr rfl fun a _ => by ring

end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
