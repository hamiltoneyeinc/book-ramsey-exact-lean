module
public import LeapsInBounds.Proofs.BookRamsey915.Factors

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix BasisData
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def mass (a j : I) := (joint G).U a j ^ 2
def kernelSet := univ.filter fun i => (joint G).k i = 0

def sign (j : I) : ℤ := if 0 ≤ (joint G).t j then 1 else -1

theorem evenSign : ∃ z : ℤ, ∑ j, sign G j = 2*z := by
  let f := fun j => if 0 ≤ (joint G).t j then (1:ℤ) else 0
  have e (j) : sign G j = 2*f j - 1 := by unfold sign f; split <;> decide
  refine ⟨(∑ j, f j)-25,?_⟩
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_option,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

lemma colMass (j : I) : ∑ a, mass G a j = 1 := by
  simp only [mass,sq,(joint G).cols,ite_true]

lemma rowMass (a : I) : ∑ j, mass G a j = 1 := by
  simp only [mass,sq,(joint G).rows,ite_true]

lemma signedMass :
    ∃ z : ℤ, (∑ a, ∑ j, mass G a j * (sign G j:ℝ)) = 2*(z:ℝ) := by
  obtain ⟨z,e⟩ := evenSign G
  refine ⟨z,?_⟩
  rw [sum_comm]
  simp only [← sum_mul,colMass,one_mul]
  exact_mod_cast e

private lemma power (A U : Matrix I I ℝ) (f : I → ℝ)
    (h : ∀ i j, (A*U) i j = U i j*f j) (p : ℕ) (i j) :
    (A^p*U) i j = U i j*f j^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [h,← mul_assoc,← sum_mul]
    change (A^p*U) i j * f j = _
    rw [ih,pow_succ,mul_assoc]

theorem moments (a : I) (p q : ℕ) :
    (∑ j, mass G a j * ((joint G).t j^p * (joint G).k j^q)) =
      (adj G ^ p * defic G ^ q) a a := by
  let U := (joint G).U
  have right : U * Uᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply,Matrix.one_apply]; exact (joint G).rows i j
  have m (i j) : (adj G ^ p * defic G ^ q * U) i j =
      U i j * ((joint G).t j^p * (joint G).k j^q) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    have h := power _ _ _ (joint G).ku q
    change ∑ k, (adj G ^ p) i k * (defic G ^ q * (joint G).U) k j = _
    simp_rw [h,← mul_assoc,← sum_mul]
    change (adj G ^ p * (joint G).U) i j * (joint G).k j^q = _
    rw [power _ _ _ (joint G).tu p,mul_assoc]
  have proj : adj G ^ p * defic G ^ q = (adj G ^ p * defic G ^ q * U) * Uᵀ := by
    rw [Matrix.mul_assoc,right,Matrix.mul_one]
  conv_rhs => rw [proj,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [m,Matrix.transpose_apply]
  unfold mass U
  ring

theorem kernelBalance :
    Even (kernelSet G).card ∧ (∑ i ∈ kernelSet G, (joint G).t i) = 0 ∧
    ∃ b : ℕ, Even b ∧ b ≤ G.cleans.card ∧
      2*G.cleans.card ≤ (kernelSet G).card + b ∧
      (4*(G.cleans.card:ℤ))^2 ≤ ((G.cleans.card:ℤ)-b)*
        (G.cleans.card*(G.cleans.card+15 : ℤ) - 65*b) := by
  obtain ⟨h,ev,rk,zero,_,u⟩ := G.gap6_kernel_trace (.inr (.inl rfl))
  obtain ⟨b,be,bc,le,c⟩ := u G.cleans fun i hi => (mem_filter.mp hi).2
  have eq : kernelSet G = univ.filter (fun i =>
      h.eigenvalues i ^ 2 = (↑(4*(↑(9:ℕ):ℤ)+13+16) : ℝ)) := by
    ext i
    have e := (joint G).value i
    change 4*(joint G).k i = 65-h.eigenvalues i^2 at e
    simp only [kernelSet,mem_filter,mem_univ,true_and]
    norm_num
    constructor <;> intro a <;> linarith only [e,a]
  rw [eq]
  refine ⟨ev,zero,b,be,bc,by omega,?_⟩
  norm_num at c
  exact c

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
