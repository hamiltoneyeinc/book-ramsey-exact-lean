module
public import LeapsInBounds.Proofs.BookRamsey915.FiveEntries

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "B" => BookGraph.borderedAdjacency (m := 9)
local notation "D" => BookGraph.borderedDeficit (m := 9)
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

lemma trB (t : G.T 23 = -5) : (B G).trace = 184 := by
  have e := G.border_traces.1
  norm_num [t] at e
  exact e

lemma trD (t : G.T 23 = -5) : (D G).trace = 18 := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,show D G none none = 3 by rfl,
    dOrd G t,zeroE,ite_true,zero_add,← mul_sum,sumX G t]
  decide

lemma trDB (t : G.T 23 = -5) :
    (D G * B G).trace = -98 + 2*(∑ i, G.red i) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,mixed00 G t,mixedDiag G t,
    sum_sub_distrib,sum_add_distrib,← mul_sum,sumX G t,sumW G t]
  ring

lemma trDD (t : G.T 23 = -5) :
    (D G * D G).trace = 64 + ∑ i, squareRow G i := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,square00 G t,squareDiag G t,
    sum_add_distrib,← mul_sum,sumX G t]
  ring

lemma trDBD (t : G.T 23 = -5) :
    (D G * B G * D G).trace = 112 - (∑ i, G.low i*G.w i) +
      6*(∑ i, G.low i*G.red i) + (∑ i, ∑ j, G.E i j*mixed G i j) := by
  have h (i : V) : G.low i*(7*G.low i + 2*G.red i - G.w i) =
      7*G.low i + 2*(G.low i*G.red i) - G.low i*G.w i := by
    rcases binary G t i with e|e <;> rw [e] <;> ring
  rw [contract G t _ (symDB G)]
  simp only [mixed00 G t,mixed0 G t,mixedDiag G t,h,mul_add,← sq,bx G t,
    sum_sub_distrib,sum_add_distrib,← mul_sum,sumX G t,mixed]
  ring

private def common (i j : V) := ∑ k, G.E i k*G.E j k
private def cost (i j : V) := G.E i j*(squareRow G i - G.E i j^2)

private lemma wedge (i j : V) :
    2*(G.E i j*common G i j) ≤ cost G i j + cost G j i := by
  have h (k : V) (_ : k ∈ univ) :
      2*(G.E i k*G.E j k) ≤ G.E i k^2 - (if k = j then G.E i j^2 else 0) +
        (G.E j k^2 - (if k = i then G.E j i^2 else 0)) := by
    by_cases a : k = j
    · subst k
      by_cases e : j = i
      · subst j; simp [zeroE]
      simp [zeroE,e]
    by_cases b : k = i
    · subst k; simp [zeroE,a]
    simp only [a,b,ite_false,sub_zero]
    nlinarith only [sq_nonneg (G.E i k - G.E j k)]
  have e := sum_le_sum h
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum] at e
  have v := mul_le_mul_of_nonneg_left e (G.E_nonneg i j)
  unfold cost squareRow common
  rw [G.E_symm j i] at v ⊢
  linarith only [v]

private lemma wedges :
    (∑ i, ∑ j, G.E i j * common G i j) ≤
      ∑ i, ∑ j, G.E i j^2 * (G.w i - G.E i j) := by
  have a := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => wedge G i j
  simp only [sum_add_distrib,← mul_sum] at a
  rw [sum_comm (f := fun i j => cost G j i)] at a
  have e (i : V) : (∑ j, cost G i j) = ∑ j, G.E i j^2 * (G.w i - G.E i j) := by
    unfold cost squareRow w
    simp only [mul_sub,sum_sub_distrib,← sum_mul,fun j => mul_comm (G.E i j) (G.E i j^2)]
    ring
  simp only [e] at a
  linarith only [a]

private lemma xswap :
    (∑ i, ∑ j, G.low j*G.E i j^2) = ∑ i, G.low i * squareRow G i := by
  rw [sum_comm]
  unfold squareRow
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.E_symm j i]

lemma trDDD (t : G.T 23 = -5) :
    (D G * D G * D G).trace ≤ 252 + 3*(∑ i, G.low i*G.loss i) +
      9*(∑ i, G.low i*squareRow G i) +
      (∑ i, ∑ j, G.E i j^2*(G.w i - G.E i j)) := by
  have m (i j : V) :
      G.E i j*(D G * D G) (some i) (some j) =
      G.low i*(G.E i j*G.low j) + G.E i j*common G i j +
      3*(G.low i*G.E i j^2) + 3*(G.low j*G.E i j^2) := by
    rw [squareOrd G t,dOrd G t]
    unfold common
    split
    · subst j; rw [zeroE]; ring
    ring
  have l (i : V) (a b : ℤ) :
      G.low i * (a*G.low i + b) = a*G.low i + G.low i*b := by
    rcases binary G t i with e|e <;> rw [e] <;> ring
  rw [contract G t _ (symDD G)]
  simp only [square00 G t,square0 G t,squareDiag G t,l,m,sum_add_distrib,
    ← mul_sum,sumX G t,xswap G]
  unfold squareRow loss mass
  linarith only [wedges G]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
