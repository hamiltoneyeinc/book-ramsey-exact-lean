module
public import LeapsInBounds.Proofs.BookRamsey915.TopSpace

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData

noncomputable section
open Matrix
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T K : Matrix ι ι ℝ}
variable (F : BasisData T K)

def represents (f : ι → ℝ) :=
  ∃ A : Matrix ι ι ℤ, ∀ i j, (A.map (Int.castRingHom ℝ) * F.U) i j = F.U i j*f j

lemma repConst (c : ℤ) : F.represents (fun _ => (c:ℝ)) := by
  refine ⟨Matrix.diagonal (fun _ => c),fun i j => ?_⟩
  simp [Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,mul_comm]

lemma repAdd {f g : ι → ℝ} (a : F.represents f) (b : F.represents g) :
    F.represents (fun i => f i+g i) := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  refine ⟨A+B,fun i j => ?_⟩
  have e : (A+B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) + B.map (Int.castRingHom ℝ) := by ext; simp
  rw [e,Matrix.add_mul,Matrix.add_apply,u,v,mul_add]

lemma repSub {f g : ι → ℝ} (a : F.represents f) (b : F.represents g) :
    F.represents (fun i => f i-g i) := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  refine ⟨A-B,fun i j => ?_⟩
  have e : (A-B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ) := by ext; simp
  rw [e,Matrix.sub_mul,Matrix.sub_apply,u,v,mul_sub]

lemma repMul {f g : ι → ℝ} (a : F.represents f) (b : F.represents g) :
    F.represents (fun i => f i*g i) := by
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  refine ⟨A*B,fun i j => ?_⟩
  rw [Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_apply]
  simp_rw [v,← mul_assoc,← sum_mul]
  change (A.map (Int.castRingHom ℝ)*F.U) i j*g j = _
  rw [u]

open Polynomial in
lemma factorization {f : ι → ℝ} (a : F.represents f) :
    ∃ p : ℤ[X], p.Monic ∧ p.map (Int.castRingHom ℝ) = ∏ i, (X-C (f i)) := by
  obtain ⟨A,h⟩ := a
  let R := A.map (Int.castRingHom ℝ)
  have l : F.Uᵀ*F.U = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact F.cols i j
  have r : F.U*F.Uᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact F.rows i j
  have e : R*F.U = F.U*Matrix.diagonal f := by ext i j; rw [Matrix.mul_diagonal]; exact h i j
  refine ⟨A.charpoly,Matrix.charpoly_monic _,?_⟩
  have d : R = F.U * (Matrix.diagonal f * F.Uᵀ) := by
    rw [← Matrix.mul_assoc,← e,Matrix.mul_assoc,r,Matrix.mul_one]
  rw [← Matrix.charpoly_map,show A.map _ = R from rfl,d,Matrix.charpoly_mul_comm,
    Matrix.mul_assoc,l,Matrix.mul_one,Matrix.charpoly_diagonal]

open Polynomial in
lemma wholeProduct {f : ι → ℝ} (a : F.represents f) (s : Finset ι)
    (out : ∀ i ∉ s, f i = 0) : ∃ z : ℤ, (z:ℝ) = ∏ i ∈ s, f i := by
  obtain ⟨p,_,u⟩ := F.factorization a
  have cp : p.map (Int.castRingHom ℝ) =
      X ^ sᶜ.card * ∏ i ∈ s, (X-C (f i)) := by
    rw [u,← prod_mul_prod_compl s (fun i => X-C (f i)),mul_comm]
    have z : (∏ i ∈ sᶜ, (X-C (f i))) = ∏ _ ∈ sᶜ, (X:ℝ[X]) :=
      prod_congr rfl fun i hi => by rw [out i (mem_compl.mp hi),map_zero,sub_zero]
    rw [z,prod_const]
  let q := p /ₘ (X ^ sᶜ.card)
  have facts : q.map (Int.castRingHom ℝ) = ∏ i ∈ s, (X-C (f i)) := by
    unfold q
    rw [Polynomial.map_divByMonic _ (monic_X_pow _),cp,Polynomial.map_pow,
      Polynomial.map_X,mul_divByMonic_cancel_left _ (monic_X_pow _)]
  have ev := congrArg (Polynomial.eval 0) facts
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,zero_sub,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,
    Int.coe_castRingHom] at ev
  refine ⟨(∏ _ ∈ s, (-1:ℤ)) * q.coeff 0,?_⟩
  push_cast
  rw [ev,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by ring

lemma productBound {f : ι → ℝ} (a : F.represents f) (s : Finset ι)
    (out : ∀ i ∉ s, f i = 0) (nz : ∀ i ∈ s, f i ≠ 0) : 1 ≤ ∏ i ∈ s, |f i| := by
  obtain ⟨z,e⟩ := F.wholeProduct a s out
  have n : z ≠ 0 := by
    exact_mod_cast (show (z:ℝ) ≠ 0 from e.symm ▸ prod_ne_zero_iff.mpr nz)
  rw [← Finset.abs_prod,← e]
  exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr n; omega)

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData
