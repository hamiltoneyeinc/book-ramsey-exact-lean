module
public import LeapsInBounds.Proofs.BookRamsey915.Spectrum

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure BasisData (T K : Matrix ι ι ℝ) where
  U : Matrix ι ι ℝ
  t : ι → ℝ
  k : ι → ℝ
  value : ∀ j, 4*k j = 65 - t j^2
  rows : ∀ i j, ∑ l, U i l * U j l = if i = j then 1 else 0
  cols : ∀ i j, ∑ l, U l i * U l j = if i = j then 1 else 0
  tu : ∀ i j, (T*U) i j = U i j*t j
  ku : ∀ i j, (K*U) i j = U i j*k j

def data (T K : Matrix ι ι ℝ) (sym : T.IsHermitian)
    (square : ∀ i j, (T*T) i j = (if i = j then 65 else 0) - 4*K i j) :
    BasisData T K := by
  let l := sym.eigenvalues
  let U := (sym.eigenvectorUnitary : Matrix ι ι ℝ)
  have bu (i j) : (T*U) i j = U i j * l j := by
    have e := congrFun (sym.mulVec_eigenvectorBasis j) i
    simpa [U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  refine ⟨U,l,fun i => (65-l i^2)/4,fun i => by ring,?_,?_,bu,?_⟩
  · intro i j
    have u : U * star U = 1 := Unitary.coe_mul_star_self _
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using
      congrArg (· i j) u
  · intro i j
    have u : star U * U = 1 := Unitary.coe_star_mul_self _
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using
      congrArg (· i j) u
  intro i j
  have e : ((T*T)*U) i j = U i j * l j ^ 2 := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [bu,← mul_assoc,← sum_mul]
    change (T*U) i j * l j = _
    rw [bu]; ring
  rw [Matrix.mul_apply] at e
  simp only [square,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    mul_assoc,← mul_sum] at e
  rw [Matrix.mul_apply]
  linarith only [e]

variable {T K : Matrix ι ι ℝ}
namespace BasisData
variable (F : BasisData T K)

def coeff (v : ι → ℝ) (j : ι) := ∑ i, F.U i j * v i
def combine (a : ι → ℝ) (i : ι) := ∑ j, F.U i j * a j

lemma expand (v : ι → ℝ) : F.combine (F.coeff v) = v := by
  funext i
  simp only [combine,coeff,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,F.rows,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

lemma recover (v : ι → ℝ) : F.coeff (F.combine v) = v := by
  funext i
  simp only [combine,coeff,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,F.cols,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

lemma action (A : Matrix ι ι ℝ) (a : ι → ℝ)
    (h : ∀ i j, (A*F.U) i j = F.U i j*a j) (v : ι → ℝ) :
    A *ᵥ F.combine v = F.combine (fun j => a j*v j) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,combine,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,← Matrix.mul_apply,h]

lemma dot (v a : ι → ℝ) :
    (∑ i, v i*F.combine a i) = ∑ j, F.coeff v j*a j := by
  simp only [combine,coeff,mul_sum,sum_mul,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

def Space (K : Matrix ι ι ℝ) (r : ℝ) (v : ι → ℝ) :=
  ∀ i, (K *ᵥ v) i = r*v i

lemma supported {r : ℝ} {v : ι → ℝ} (h : Space K r v) (j : ι)
    (ne : F.k j ≠ r) : F.coeff v j = 0 := by
  have a := F.action _ _ F.ku (F.coeff v)
  rw [F.expand] at a
  have b := congrArg (fun w => F.coeff w j) a
  rw [F.recover] at b
  have c : F.coeff (K *ᵥ v) j = r*F.coeff v j := by
    simp only [coeff,mul_sum]
    exact sum_congr rfl fun i _ => by rw [h]; ring
  rw [c] at b
  exact (mul_eq_zero.mp (show (F.k j-r)*F.coeff v j = 0 by linarith only [b])).resolve_left
    (sub_ne_zero.mpr ne)

include F in
lemma absolute {r : ℝ} (mx : ∀ j, F.k j ≤ r) (nn : ∀ i j, 0 ≤ K i j)
    {v : ι → ℝ} (h : Space K r v) : Space K r (fun i => |v i|) := by
  let w := fun i => |v i|
  have e (i) : r*w i ≤ (K *ᵥ w) i := by
    have a : |(K *ᵥ v) i| ≤ (K *ᵥ w) i := by
      simp only [Matrix.mulVec,dotProduct,w]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
        by rw [abs_mul,abs_of_nonneg (nn i j)])
    rw [h,abs_mul] at a
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans a
  have eq := F.action _ _ F.ku (F.coeff w)
  rw [F.expand] at eq
  have bound := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (e i) (show 0 ≤ w i from abs_nonneg _)
  have nrm := F.dot w (F.coeff w)
  rw [F.expand] at nrm
  simp only [eq,F.dot,mul_left_comm (w _) r,← mul_sum,nrm] at bound
  have q (j) (_ : j ∈ univ) : 0 ≤ (r-F.k j)*F.coeff w j^2 :=
    mul_nonneg (sub_nonneg.mpr (mx j)) (sq_nonneg _)
  have z : (∑ j, (r-F.k j)*F.coeff w j^2) = 0 := by
    apply le_antisymm _ (sum_nonneg q)
    have i (j) : (r-F.k j)*F.coeff w j^2 =
        r*(F.coeff w j*F.coeff w j) - F.coeff w j*(F.k j*F.coeff w j) := by ring
    simp only [i,sum_sub_distrib,← mul_sum]
    linarith only [bound]
  have p (j) : F.k j*F.coeff w j = r*F.coeff w j := by
    have a := (sum_eq_zero_iff_of_nonneg q).mp z j (mem_univ _)
    rcases mul_eq_zero.mp a with e|e
    · rw [sub_eq_zero.mp e]
    rw [sq_eq_zero_iff.mp e]; ring
  intro i
  change (K *ᵥ w) i = r*w i
  rw [eq]
  conv_rhs => rw [← F.expand w]
  simp only [combine,p,mul_sum]
  exact sum_congr rfl fun j _ => by ring

end BasisData
end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
