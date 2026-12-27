module

public import LeapsInBounds.Proofs.BookRamsey915.Spectrum

@[expose] public section
open Matrix Finset
namespace LeapsInBounds.Proofs.BookRamsey915

set_option maxHeartbeats 1000000
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Subtract the projection onto the clean columns and their images.
The images are first made orthogonal to the coordinate columns. -/
private theorem residual (T : Matrix ι ι ℝ) (E : Matrix ι κ ℝ)
    (sym : Tᵀ = T) (orth : Eᵀ * E = 1) (sq : T * (T * E) = (65 : ℝ) • E)
    (inv : IsUnit ((65 : ℝ) • (1 : Matrix κ κ ℝ) - (Eᵀ * (T * E)) * (Eᵀ * (T * E)))) :
    let M := T - (8 : ℝ) • (1 : Matrix ι ι ℝ)
    ∃ Y Z : Matrix κ ι ℝ, let H := M - E * Y - T * E * Z
      (H * Hᵀ).trace = (M * Mᵀ).trace - 258 * Fintype.card κ := by
  intro M
  let L := Eᵀ * (T * E)
  let D := (65 : ℝ) • (1 : Matrix κ κ ℝ) - L * L
  let R := T * E - E * L
  have et : Eᵀ * R = 0 := by
    unfold R
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Eᵀ E, orth, Matrix.one_mul, sub_self]
  have re : Rᵀ * E = 0 := by simpa using congrArg Matrix.transpose et
  have tr : T * R = E * D - R * L := by
    rw [show R = T * E - E * L from rfl, Matrix.mul_sub, sq]
    simp only [D, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  have rr : Rᵀ * R = D := by
    calc
      _ = Eᵀ * (T * R) - Lᵀ * (Eᵀ * R) := by
        conv_lhs => lhs; unfold R
        simp only [transpose_sub, transpose_mul, sym, Matrix.sub_mul, Matrix.mul_assoc]
      _ = D := by rw [tr, et, Matrix.mul_sub, ← Matrix.mul_assoc, orth,
        ← Matrix.mul_assoc, et]; simp
  have di := D.isUnit_iff_isUnit_det.mp inv
  let Y := Eᵀ * M
  let Z := D⁻¹ * (Rᵀ * M)
  let H := M - E * Y - R * Z
  have eh : Eᵀ * H = 0 := by
    simp only [H, Matrix.mul_sub, ← Matrix.mul_assoc, orth, et, Matrix.one_mul,
      Matrix.zero_mul, Y, sub_self]
  have rh : Rᵀ * H = 0 := by
    simp only [H, Matrix.mul_sub, ← Matrix.mul_assoc, re, rr, Matrix.zero_mul, sub_zero]
    unfold Z
    rw [← Matrix.mul_assoc D D⁻¹, D.mul_nonsing_inv di, Matrix.one_mul,
      sub_self]
  have hh : (H * Hᵀ).trace = (H * Mᵀ).trace := by
    have a : Hᵀ * H = Mᵀ * H := by
      conv_lhs => lhs; unfold H
      simp [Matrix.sub_mul, Matrix.mul_assoc, eh, rh]
    rw [trace_mul_comm, a, trace_mul_comm]
  refine ⟨Y - L * Z, Z, ?_⟩
  have eq : M - E * (Y - L * Z) - T * E * Z = H := by
    simp only [H, R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  dsimp only
  rw [eq, hh]
  let P := M * Mᵀ
  have pp : P = T * T - (16 : ℝ) • T + (64 : ℝ) • (1 : Matrix ι ι ℝ) := by
    simp only [P, M, transpose_sub, transpose_smul, transpose_one, sym, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    module
  have pe : Eᵀ * (P * E) = (129 : ℝ) • (1 : Matrix κ κ ℝ) - (16 : ℝ) • L := by
    rw [pp]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc T T E, sq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, orth, L]
    module
  have sr : T * (T * R) = (65 : ℝ) • R := by
    unfold R
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc T E L,
      ← Matrix.mul_assoc T (T * E) L, sq, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have pr : Rᵀ * (P * R) = (129 : ℝ) • D + (16 : ℝ) • (D * L) := by
    have rtr : Rᵀ * (T * R) = -(D * L) := by
      rw [tr, Matrix.mul_sub, ← Matrix.mul_assoc, re, ← Matrix.mul_assoc, rr]; simp
    rw [pp]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc T T R, sr, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, rr, rtr]
    module
  have ey : (E * Y * Mᵀ).trace = ((129 : ℝ) • (1 : Matrix κ κ ℝ) - (16 : ℝ) • L).trace := by
    rw [← pe, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    simp only [Y, P, Matrix.mul_assoc]
  have rz : (R * Z * Mᵀ).trace = ((129 : ℝ) • (1 : Matrix κ κ ℝ) + (16 : ℝ) • L).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    have z : Z * (Mᵀ * R) = D⁻¹ * (Rᵀ * (P * R)) := by simp only [Z, P, Matrix.mul_assoc]
    rw [z, pr, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, D.nonsing_inv_mul di, Matrix.one_mul]
  simp only [H, Matrix.sub_mul, Matrix.trace_sub, ey, rz, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_one, smul_eq_mul]
  ring

private theorem invertibleClean (L : Matrix κ κ ℤ)
    (sym : (L.map (Int.castRingHom ℝ)).IsHermitian)
    (irr : Irrational (Real.sqrt (65 : ℤ))) (size : Fintype.card κ ≤ 13)
    (diag : ∀ i, L i i = 4) (off : ∀ i j, i ≠ j → L i j ^ 2 = 1) :
    let B := L.map (Int.castRingHom ℝ)
    IsUnit ((65 : ℝ) • (1 : Matrix κ κ ℝ) - B * B) := by
  intro B
  let D := (65 : ℝ) • (1 : Matrix κ κ ℝ) - B * B
  obtain ⟨ev,rk,_,cs⟩ := BookGraph.CleanSpectrum.estimate L sym 65 (by decide)
    irr D 1 one_ne_zero (by simp [D,B])
  have row (i j : κ) : L i j * L j i = 1 + if i = j then 15 else 0 := by
    have s : L j i = L i j := by
      simpa [Matrix.conjTranspose_apply] using congrArg (· i j) sym.eq
    rw [s, ← pow_two]
    by_cases v : i = j
    · subst j; norm_num [diag]
    rw [ite_eq_right v,add_zero,off i j v]
  have t : L.trace = 4 * (Fintype.card κ : ℤ) := by simp [Matrix.trace,diag,mul_comm]
  have t2 : (L*L).trace = (Fintype.card κ : ℤ)*(Fintype.card κ+15) := by
    simp [Matrix.trace,Matrix.mul_apply,row,sum_add_distrib]
  rw [t,t2] at cs
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  change D.rank = _
  generalize (#{i | sym.eigenvalues i ^ 2 = ((65:ℤ):ℝ)}) = b at *
  rw [Nat.even_iff] at ev
  by_contra h
  have lb : 2 ≤ b := by omega
  have a : (Fintype.card κ : ℤ)*(Fintype.card κ+15) - 65*b ≤
      (Fintype.card κ : ℤ)*(Fintype.card κ+15) - 130 := by omega
  have r : 0 < (D.rank : ℤ) := by
    by_contra! h'
    rw [show (D.rank:ℤ) = 0 by omega, zero_mul] at cs
    nlinarith [show (2:ℤ) ≤ Fintype.card κ by omega]
  have v := le_trans cs (mul_le_mul_of_nonneg_left a r.le)
  have g : (Fintype.card κ : ℤ)*(Fintype.card κ+15) ≤ 28*(Fintype.card κ : ℤ) := by
    nlinarith [show (Fintype.card κ : ℤ) ≤ 13 by omega]
  have v' := le_trans v (mul_le_mul_of_nonneg_left (sub_le_sub g (le_refl (130 : ℤ))) r.le)
  have nn : 0 ≤ 28*(Fintype.card κ : ℤ)-130 :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans v') r
  nlinarith only [v',show (Fintype.card κ : ℤ) ≤ 13 by omega,mul_le_mul_of_nonneg_right
    (show (D.rank:ℤ) ≤ Fintype.card κ - 2 by omega) nn,
    mul_nonneg (show (0:ℤ) ≤ 13 - Fintype.card κ by omega)
      (show (0:ℤ) ≤ Fintype.card κ - 4 by omega)]

private lemma classSum (F : Finset ι) (M H : Matrix ι ι ℝ) (s : ι → ℝ)
    (sg : ∀ i ∈ F, s i ^ 2 = 1)
    (same : ∀ i ∈ F, ∀ j ∈ F, ∀ k, s i * (M i k - H i k) = s j * (M j k - H j k))
    (cost : ι → ℝ) (bound : ∀ i ∈ F, cost i * F.card ≤
      2 * ∑ j ∈ F, ((M * Mᵀ) i i - s i * s j * (M * Mᵀ) i j)) :
    ∑ i ∈ F, cost i ≤ 2 * ∑ i ∈ F, (H * Hᵀ) i i := by
  by_cases e : F = ∅
  · simp [e]
  have pos : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  let f (i j) := (M * Mᵀ) i i - s i * s j * (M * Mᵀ) i j
  let g (i j) := (H * Hᵀ) i i - s i * s j * (H * Hᵀ) i j
  have pair (i) (hi : i ∈ F) (j) (hj : j ∈ F) : f i j + f j i = g i j + g j i := by
    simp only [f,g,Matrix.mul_apply,transpose_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    have a : (s i * M i k - s j * M j k)^2 = (s i * H i k - s j * H j k)^2 := by
      congr 1; linarith only [same i hi j hj k]
    linear_combination a + (H i k^2 - M i k^2) * sg i hi + (H j k^2 - M j k^2) * sg j hj
  have total := sum_congr (s₁ := F) rfl fun i hi => sum_congr (s₁ := F) rfl (pair i hi)
  simp only [sum_add_distrib] at total
  rw [sum_comm (f := fun i j => f j i),sum_comm (f := fun i j => g j i)] at total
  have nonneg : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, s i * s j * (H * Hᵀ) i j := by
    have eq : (∑ i ∈ F, ∑ j ∈ F, s i * s j * (H * Hᵀ) i j) =
        ∑ k, (∑ i ∈ F, s i * H i k)^2 := by
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm (s := univ) (t := F)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := univ) (t := F)]
      simp only [Matrix.mul_apply,transpose_apply,mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [eq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have top : (∑ i ∈ F, ∑ j ∈ F, g i j) ≤ (F.card:ℝ) * ∑ i ∈ F, (H * Hᵀ) i i := by
    simp only [g,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    exact sub_le_self _ nonneg
  have lo : (∑ i ∈ F, cost i * F.card) ≤ ∑ i ∈ F, 2 * ∑ j ∈ F, f i j := sum_le_sum bound
  rw [← sum_mul,← mul_sum] at lo
  apply le_of_mul_le_mul_right _ pos
  linarith only [total,top,lo]

/-- Vertices with equal signed clean rows can be charged against the
remaining squared norm after removing the clean span. -/
theorem projectedBound (A : Matrix ι ι ℤ) (C : Finset ι) (size : C.card ≤ 13)
    (irr : Irrational (Real.sqrt (65 : ℤ)))
    (sym : ∀ i j, A i j = A j i)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then 65 else 0)
    (diag : ∀ i ∈ C, A i i = 4) (off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → A i j ^ 2 = 1)
    (F : Finset ι) (dis : ∀ i ∈ F, i ∉ C)
    (s cost : ι → ℤ) (sg : ∀ i ∈ F, s i ^ 2 = 1)
    (bound : let M := A - (8:ℤ) • (1 : Matrix ι ι ℤ)
             ∀ i ∈ F, let D := F.filter fun j => ∀ a ∈ C, s j * A j a = s i * A i a
             cost i * D.card ≤ 2 * ∑ j ∈ D, ((M * Mᵀ) i i - s i * s j * (M * Mᵀ) i j)) :
    let M := A - (8:ℤ) • (1 : Matrix ι ι ℤ)
    ∑ i ∈ F, cost i ≤ 2 * ((M * Mᵀ).trace - 258 * (C.card:ℤ)) := by
  intro M
  let T := A.map (Int.castRingHom ℝ)
  let E : Matrix ι C ℝ := Matrix.of fun i a => if i = a.val then 1 else 0
  have et (i : ι) (a : C) : (T * E) i a = T i a := by
    simp [Matrix.mul_apply,E]
  have orth : Eᵀ * E = 1 := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.one_apply, transpose_apply,Matrix.of_apply]
    simp [eq_comm]
  have sy : Tᵀ = T := by ext i j; simp [T,sym j i]
  have sqT : T * (T * E) = (65:ℝ) • E := by
    ext i a
    rw [Matrix.mul_apply]
    simp only [et]
    have v : (A*A) i a = (A*A) a i :=
      sum_congr rfl fun j _ => by dsimp only; rw [sym i j,sym j a,mul_comm]
    change (T*T) i a = _
    unfold T
    rw [← Matrix.map_mul,Matrix.map_apply,v,sq a a.property]
    simp [E,eq_comm]
  let L : Matrix C C ℤ := A.submatrix Subtype.val Subtype.val
  have l : (L.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [L,Matrix.conjTranspose_apply,sym j.val i.val]
  have m : Eᵀ * (T * E) = L.map (Int.castRingHom ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [et,transpose_apply,E,Matrix.of_apply]
    simp [T,L]
  have inv := invertibleClean L l irr (by simpa using size)
    (fun i => diag i i.property)
    (fun i j ne => off i i.property j j.property (fun e => ne (Subtype.ext e)))
  rw [← m] at inv
  obtain ⟨Y,Z,h⟩ := residual T E sy orth sqT inv
  let N := T - (8:ℝ) • (1 : Matrix ι ι ℝ)
  let H := N - E * Y - T * E * Z
  have nm : N = M.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [N,M,T,Matrix.one_apply, Matrix.map_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Int.coe_castRingHom]
    split <;> norm_num
  have nn (i j) : (N*Nᵀ) i j = ((M*Mᵀ) i j:ℝ) := by
    simp [Matrix.mul_apply,nm]
  let key (i : ι) (a : C) := s i * A i a
  let w := fun i => (cost i:ℝ)
  have per (v) (_ : v ∈ F.image key) :
      ∑ i ∈ F.filter (fun j => key j = v), w i ≤
      ∑ i ∈ F.filter (fun j => key j = v), 2 * (H * Hᵀ) i i := by
    rw [← mul_sum]
    apply classSum _ N H (fun i => (s i:ℝ)) _ _ w
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      have eq : F.filter (fun j => key j = v) =
          F.filter (fun j => ∀ t ∈ C, s j * A j t = s i * A i t) := by
        rw [← b]
        ext j
        simp only [mem_filter,funext_iff,key,Subtype.forall]
      rw [eq]
      simp only [nn,w]
      exact_mod_cast bound i a
    · intro i hi
      exact_mod_cast sg i (mem_filter.mp hi).1
    intro i hi j hj k
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have z (u) (hu : u ∈ F) : (E*Y) u k = 0 := by
      have ne (a : C) : u ≠ a.val := by rintro rfl; exact dis _ hu a.property
      simp [E,Matrix.mul_apply,ne]
    simp only [H, Matrix.sub_apply,z i (mem_filter.mp hi).1,z j (mem_filter.mp hj).1,
      sub_zero,sub_sub_cancel,Matrix.mul_apply (M := T * E),et,mul_sum,← mul_assoc]
    refine sum_congr rfl fun a _ => congrArg (· * Z a k) ?_
    change (s i:ℝ) * (A i a:ℝ) = (s j:ℝ) * (A j a:ℝ)
    exact_mod_cast (show s i * A i a = s j * A j a from congrFun eq a)
  have all := sum_le_sum per
  have maps : ∀ i ∈ F, key i ∈ F.image key := fun i hi => mem_image_of_mem key hi
  rw [sum_fiberwise_of_maps_to maps, sum_fiberwise_of_maps_to maps, ← mul_sum] at all
  have sub : ∑ i ∈ F, (H * Hᵀ) i i ≤ (H * Hᵀ).trace := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    simp only [Matrix.mul_apply,transpose_apply,← pow_two]
    exact sum_nonneg fun _ _ => sq_nonneg _
  change (H * Hᵀ).trace = (N * Nᵀ).trace - 258 * Fintype.card ↥C at h
  have z := all.trans (mul_le_mul_of_nonneg_left sub (by norm_num))
  rw [h,Fintype.card_coe] at z
  simp only [Matrix.trace,diag_apply,nn,w] at z
  unfold Matrix.trace
  simp only [diag_apply]
  exact_mod_cast z

end LeapsInBounds.Proofs.BookRamsey915
