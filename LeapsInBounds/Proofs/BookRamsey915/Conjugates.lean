module
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import LeapsInBounds.Proofs.BookRamsey915.Norm

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData

noncomputable section
open Matrix
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T K : Matrix ι ι ℝ}
variable (F : BasisData T K)
open Polynomial

lemma integralValue {f : ι → ℝ} (a : F.represents f) (j : ι) : IsIntegral ℤ (f j) := by
  obtain ⟨p,h,e⟩ := F.factorization a
  refine ⟨p,h,?_⟩
  rw [eval₂_eq_eval_map,show algebraMap ℤ ℝ = Int.castRingHom ℝ by rfl,e,
    Polynomial.eval_prod]
  exact prod_eq_zero (mem_univ j) (by simp)

private lemma conjugate (s : ℝ) (S : ℤ) (hs : s^2 = S) (irr : Irrational s)
    (f : ℤ[X]) : (f.map (Int.castRingHom ℝ)).IsRoot s ↔
      (f.map (Int.castRingHom ℝ)).IsRoot (-s) := by
  have e : ∃ a b : ℤ, (f.map (Int.castRingHom ℝ)).eval s = a + b*s ∧
      (f.map (Int.castRingHom ℝ)).eval (-s) = a - b*s := by
    induction f using Polynomial.induction_on with
    | C a => exact ⟨a,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨a,b,u,v⟩ := hf
      obtain ⟨c,d,w,z⟩ := hg
      refine ⟨a+c,b+d,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      push_cast; constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,b,u,v⟩ := ih
      refine ⟨b*S,a,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      push_cast; rw [← hs]; constructor <;> ring
  obtain ⟨a,b,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : (b:ℝ) = 0
  · simp [z]
  have ne (k : ℤ) : s ≠ (k:ℝ)/b := by simpa using irr.ne_rat ((k:ℚ)/b)
  constructor
  · intro h
    apply (ne (-a) ((eq_div_iff z).2 (by push_cast; linarith))).elim
  intro h
  exact (ne a ((eq_div_iff z).2 (by linarith))).elim

lemma flip {f : ι → ℝ} (a : F.represents f) (j : ι) (D n : ℤ)
    (sq : f j ^ 2 = D) (lo : n*n < D) (hi : D < (n+1)*(n+1)) :
    ∃ l, f l = -f j := by
  have irr : Irrational (f j) := by
    intro rat
    obtain ⟨m,hm⟩ := (F.integralValue a j).mem_range_ratCast_iff.mp rat
    have e : m*m = D := by exact_mod_cast (show (m:ℝ)*m = D by rw [hm,← pow_two,sq])
    rcases le_or_gt m (-n-1) with x|x <;> rcases le_or_gt m n with y|y <;> nlinarith
  obtain ⟨p,_,h⟩ := F.factorization a
  have e := (conjugate _ _ sq irr p).mp
    (by rw [IsRoot.def,h,Polynomial.eval_prod]; exact prod_eq_zero (mem_univ j) (by simp))
  rw [IsRoot.def,h,Polynomial.eval_prod] at e
  obtain ⟨l,_,hl⟩ := prod_eq_zero_iff.mp e
  exact ⟨l,by simpa [sub_eq_zero,eq_comm] using hl⟩

lemma notRatio {x : ℝ} (h : IsIntegral ℤ x) (m n : ℤ) (pos : 0 < m)
    (bad : ¬ m ∣ n) (eq : (m:ℝ)*x = n) : False := by
  have z : (m:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  obtain ⟨a,ha⟩ := h.mem_range_ratCast_iff.mp
    (show x ∈ Set.range Rat.cast from ⟨(n:ℚ)/m, by push_cast; exact (div_eq_iff z).mpr (by rw [mul_comm,eq])⟩)
  rw [← ha] at eq
  exact bad ⟨a,by exact_mod_cast eq.symm⟩

lemma pairAtRoot (ht : F.represents F.t) (i : ι) (a b c n : ℤ)
    (lo : n*n < b^2-4*a*c) (hi : b^2-4*a*c < (n+1)^2)
    (h : (a:ℝ)*F.root i^2 + b*F.root i + c = 0) :
    ∃ l, (a:ℝ)*(F.t i + F.t l) = 14*a-2*b ∧
      (a:ℝ)*(F.t i * F.t l) = 49*a-14*b+4*c := by
  have f := F.repAdd (F.repMul (F.repConst a) ht) (F.repConst (b-7*a))
  unfold root at h
  obtain ⟨l,e⟩ := F.flip f i (b^2-4*a*c) n
    (by push_cast; linear_combination 4*(a:ℝ)*h) lo (by linarith)
  push_cast at e
  refine ⟨l,by linarith only [e],?_⟩
  linear_combination (F.t i)*e - 4*h

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData
