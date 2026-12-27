module
public import LeapsInBounds.Proofs.BookRamsey915.FiveRows

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "B" => BookGraph.borderedAdjacency (m := 9)
local notation "D" => BookGraph.borderedDeficit (m := 9)
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def mixed (i j : V) := (D G * B G) (some i) (some j)
def squareRow (i : V) := ∑ j, G.E i j ^ 2

lemma zeroE (i : V) : G.E i i = 0 := by simp [E]
lemma d0 (i : V) : D G (some i) none = G.low i := rfl
lemma d1 (i : V) : D G none (some i) = G.low i := rfl
lemma b0 (i : V) : B G (some i) none = 1 := rfl
lemma b1 (i : V) : B G none (some i) = 1 := rfl
lemma bOrd (i j : V) :
    B G (some i) (some j) = 2*G.A i j-1 + if i = j then 5-2*G.low i else 0 := by
  rw [(G.entries i j).1]; unfold low; split <;> ring

lemma bx (t : G.T 23 = -5) (i : V) : G.low i ^ 2 = G.low i := by
  rcases binary G t i with e|e <;> rw [e] <;> decide

lemma symDB (i j : I) : (D G * B G) i j = (D G * B G) j i := by
  conv_rhs => rw [← G.gap6_bordered_equations.2]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [(G.border_symm i k).2,(G.border_symm k j).1,mul_comm]

lemma symDD (i j : I) : (D G * D G) i j = (D G * D G) j i := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [(G.border_symm i k).2,(G.border_symm k j).2,mul_comm]

lemma mixedOrd (t : G.T 23 = -5) (i j : V) :
    mixed G i j = G.low i + 3*G.low i * (B G (some i) (some j)) +
      (5-2*G.low j)*G.E i j - G.w i + 2*G.seen i j := by
  have h (k : V) : D G (some i) (some k)*B G (some k) (some j) =
      2*(G.A j k * G.E i k) - G.E i k +
      (if k = j then (5-2*G.low j)*G.E i j else 0) +
      (if i = k then 3*G.low i * (B G (some i) (some j)) else 0) := by
    rw [dOrd G t,bOrd,bOrd,G.symm k j]
    split_ifs with a b c <;> subst_vars <;> first | ring1 | contradiction | (rw [G.symm j k]; ring1)
  simp only [mixed,Matrix.mul_apply,Fintype.sum_option,d0,b1,h,
    sum_add_distrib,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,← mul_sum,
    seen,act,w]
  ring

lemma mixedOff (t : G.T 23 = -5) (i j : V) (ne : i ≠ j) :
    mixed G i j = G.low i + 3*G.low i * (2*G.A i j-1) +
      (5-2*G.low j)*G.E i j - G.w i + 2*G.seen i j := by
  rw [mixedOrd G t,bOrd,ite_eq_right ne,add_zero]

lemma mixedDiag (t : G.T 23 = -5) (i : V) :
    (D G * B G) (some i) (some i) = 7*G.low i + 2*G.red i - G.w i := by
  change mixed G i i = _
  rw [mixedOrd G t,bOrd,G.loopless,zeroE,ite_eq_left rfl]
  unfold red
  rcases binary G t i with h|h <;> rw [h] <;> ring

lemma mixed0 (t : G.T 23 = -5) (i : V) :
    (D G * B G) (some i) none = G.low i + G.w i := by
  simp only [Matrix.mul_apply,Fintype.sum_option,d0,show B G none none = -2 by rfl,b0,
    dOrd G t,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,w]
  ring

lemma mixed00 (t : G.T 23 = -5) : (D G * B G) none none = -1 := by
  simp only [Matrix.mul_apply,Fintype.sum_option,show D G none none = 3 by rfl,
    show B G none none = -2 by rfl,d1,b0,mul_one,sumX G t]
  decide

lemma squareOrd (t : G.T 23 = -5) (i j : V) :
    (D G * D G) (some i) (some j) = G.low i*G.low j +
      (∑ k, G.E i k * G.E j k) + 3*G.low i * D G (some i) (some j) +
      3*G.low j * G.E i j := by
  have h (k : V) : D G (some i) (some k)*D G (some k) (some j) =
      G.E i k * G.E j k +
      (if i = k then 3*G.low i * D G (some i) (some j) else 0) +
      (if k = j then 3*G.low j * G.E i j else 0) := by
    rw [dOrd G t,dOrd G t,dOrd G t,G.E_symm k j]
    split_ifs with a b c <;> subst_vars <;> first | ring1 | contradiction | (rw [G.E_symm j k]; ring1)
  simp only [Matrix.mul_apply,Fintype.sum_option,d0,d1,h,sum_add_distrib,sum_ite_eq,
    sum_ite_eq',mem_univ,ite_true]
  ring

lemma squareDiag (t : G.T 23 = -5) (i : V) :
    (D G * D G) (some i) (some i) = 10*G.low i + squareRow G i := by
  rw [squareOrd G t,dOrd G t,zeroE,ite_eq_left rfl]
  simp only [← sq,bx G t,squareRow]
  rcases binary G t i with e|e <;> rw [e] <;> ring

lemma square0 (t : G.T 23 = -5) (i : V) :
    (D G * D G) (some i) none = 6*G.low i + G.loss i := by
  simp only [Matrix.mul_apply,Fintype.sum_option,d0,show D G none none = 3 by rfl,
    dOrd G t,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    loss,mass]
  rcases binary G t i with e|e <;> rw [e] <;> ring

lemma square00 (t : G.T 23 = -5) : (D G * D G) none none = 14 := by
  simp only [Matrix.mul_apply,Fintype.sum_option,show D G none none = 3 by rfl,
    d0,d1,← sq,bx G t,sumX G t]
  decide

lemma contract (t : G.T 23 = -5) (H : Matrix I I ℤ) (sym : ∀ i j, H i j = H j i) :
    (H * D G).trace = 3*H none none + 2*(∑ i, G.low i*H (some i) none) +
      3*(∑ i, G.low i*H (some i) (some i)) +
      (∑ i, ∑ j, G.E i j*H (some i) (some j)) := by
  have m (i j : V) : H (some i) (some j)*D G (some j) (some i) =
      G.E i j*H (some i) (some j) +
      (if j = i then 3*(G.low i*H (some i) (some i)) else 0) := by
    rw [dOrd G t,G.E_symm j i]
    split <;> subst_vars <;> ring
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_option,m,d0,d1,
    show D G none none = 3 by rfl,fun i => sym none (some i),sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,← mul_sum,fun i => mul_comm (H (some i) none) (G.low i)]
  ring

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
