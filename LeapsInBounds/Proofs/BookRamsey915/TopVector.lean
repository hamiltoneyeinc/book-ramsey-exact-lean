module
public import LeapsInBounds.Proofs.BookRamsey915.TopSpace

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T K : Matrix ι ι ℝ}
namespace BasisData
variable (F : BasisData T K)

omit [DecidableEq ι] in
lemma transport (comm : T*K = K*T) {r : ℝ} {w : ι → ℝ} (h : Space K r w) :
    Space K r (T *ᵥ w) := by
  intro i
  rw [mulVec_mulVec,← comm,← mulVec_mulVec]
  change (∑ j, T i j*(K *ᵥ w) j) = r*(∑ j, T i j*w j)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [h]; ring

lemma borderTest (p : ι) (nz : ∀ i, i ≠ p → 0 < T p i)
    (comm : T*K = K*T) (nn : ∀ i j, 0 ≤ K i j)
    (j : ι) (mx : ∀ l, F.k l ≤ F.k j) :
    ∃ w, Space K (F.k j) w ∧ 0 < w p := by
  let v := fun i => F.U i j
  have ev : Space K (F.k j) v := by
    intro i
    change (K*F.U) i j = _
    rw [F.ku,mul_comm]
  have h := F.absolute mx nn ev
  by_cases a : v p = 0
  · refine ⟨_,transport comm h,?_⟩
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! e
      have z := F.cols j j
      change ∑ i, v i*v i = _ at z
      simp [e] at z
    have ne : i ≠ p := by rintro rfl; contradiction
    change 0 < ∑ l, T p l * |v l|
    refine lt_of_lt_of_le (mul_pos (nz i ne) (abs_pos.mpr hi))
      (single_le_sum (f := fun l => T p l * |v l|) ?_ (mem_univ i))
    intro l _
    by_cases b : l = p
    · simp [b,a]
    exact mul_nonneg (nz l b).le (abs_nonneg _)
  exact ⟨_,h,abs_pos.mpr a⟩

-- The projection of the border column is nonnegative even when the
-- maximum eigenvalue occurs on several connected components.
lemma vector (p : ι) (nz : ∀ i, i ≠ p → 0 < T p i)
    (comm : T*K = K*T) (nn : ∀ i j, 0 ≤ K i j)
    (j : ι) (mx : ∀ l, F.k l ≤ F.k j) (b : ℝ)
    (limit : ∀ l, F.k l = F.k j → F.t l < b) :
    ∃ v, Space K (F.k j) v ∧ v p = 1 ∧ (∀ i, 0 ≤ v i) ∧ (T *ᵥ v) p < b := by
  let r := F.k j
  let a := fun l => if F.k l = r then F.U p l else 0
  let v := F.combine a
  have ev : Space K r v := by
    intro i
    unfold v
    rw [F.action _ _ F.ku]
    simp only [combine,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold a
    split
    · rename_i h; rw [h]; ring
    ring
  have project (w) (h : Space K r w) : (∑ i, w i*v i) = w p := by
    unfold v
    rw [F.dot]
    conv_rhs => rw [← F.expand w]
    unfold combine
    refine sum_congr rfl fun l _ => ?_
    by_cases z : F.k l = r
    · simp [a,z,mul_comm]
    simp [F.supported h l z]
  have self := project v ev
  have pos : 0 < v p := by
    by_contra! e
    have h : ∑ i, v i*v i = 0 :=
      le_antisymm (self.le.trans e) (sum_nonneg fun i _ => mul_self_nonneg _)
    have z (i) : v i = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp h i (mem_univ _)
      exact mul_self_eq_zero.mp this
    obtain ⟨w,hw,u⟩ := F.borderTest p nz comm nn j mx
    have t := project w hw
    simp [z] at t
    exact u.ne t
  have nonneg (i) : 0 ≤ v i := by
    have t := project _ (F.absolute mx nn ev)
    rw [abs_of_pos pos] at t
    have sum : ∑ i, (|v i|-v i)^2 = 0 := by
      have e (i) : (|v i|-v i)^2 = 2*(v i*v i)-2*(|v i| *v i) := by
        rw [sub_sq,sq_abs]; ring
      simp only [e,sum_sub_distrib,← mul_sum,self,t,sub_self]
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (|v i|-v i))).mp sum i (mem_univ _)
    exact abs_eq_self.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  have tv : (T *ᵥ v) p < b*v p := by
    unfold v
    rw [F.action _ _ F.tu]
    simp only [combine,mul_sum]
    obtain ⟨i,hi⟩ : ∃ i, F.U p i * a i ≠ 0 := by
      by_contra! z
      have e : v p = 0 := sum_eq_zero fun i _ => z i
      exact pos.ne' e
    have lt (l) (h : F.U p l * a l ≠ 0) : F.U p l * (F.t l*a l) < b*(F.U p l*a l) := by
      have eq : F.k l = r := by by_contra n; simp [a,n] at h
      rw [mul_left_comm]
      apply mul_lt_mul_of_pos_right (limit l eq)
      simp only [a,ite_eq_left eq] at h ⊢
      exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm h)
    refine sum_lt_sum (fun l _ => ?_) ⟨i,mem_univ _,lt i hi⟩
    by_cases h : F.U p l * a l = 0
    · rw [mul_left_comm,h,mul_zero,mul_zero]
    exact (lt l h).le
  refine ⟨fun i => v i/v p,?_,div_self pos.ne',fun i => div_nonneg (nonneg i) pos.le,?_⟩
  · intro i
    change ∑ l, K i l * (v l/v p) = r*(v i/v p)
    simp only [← mul_div_assoc,← sum_div]
    exact congrArg (· /v p) (ev i)
  change ∑ l, T p l * (v l/v p) < b
  simp only [← mul_div_assoc,← sum_div]
  exact (div_lt_iff₀ pos).mpr tv

lemma pin (p : ι) (comm : T*K = K*T) (nn : ∀ i j, 0 ≤ K i j)
    (j : ι) (mx : ∀ l, F.k l ≤ F.k j) {v : ι → ℝ} (ev : Space K (F.k j) v)
    (one : v p = 1) (i : ι) (hi : 0 < K p i) :
    (T *ᵥ v) i = (T *ᵥ v) p * v i := by
  let a := (T *ᵥ v) p
  let w := T *ᵥ v - a • v
  have hw : Space K (F.k j) w := by
    intro k
    unfold w
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,transport comm ev,ev,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  have z : w p = 0 := by simp [w,a,one]
  have u := F.absolute mx nn hw p
  change ∑ l, K p l * |w l| = F.k j * |w p| at u
  rw [z,abs_zero,mul_zero] at u
  change ∑ l, K p l * |w l| = 0 at u
  have h := (sum_eq_zero_iff_of_nonneg (fun l _ =>
    mul_nonneg (nn p l) (abs_nonneg (w l)))).mp u i (mem_univ i)
  exact sub_eq_zero.mp (show (T *ᵥ v) i - a*v i = 0 from
    abs_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi.ne'))

end BasisData
end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
