module
public import LeapsInBounds.Proofs.BookRamsey915.IntegerProduct
public import LeapsInBounds.Proofs.BookRamsey915.Intervals

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData

noncomputable section
open Matrix
set_option maxHeartbeats 1500000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T K : Matrix ι ι ℝ}
variable (F : BasisData T K)

def root (i : ι) := (F.t i - 7)/2
def rest := univ.filter fun i => F.k i ≠ 0 ∧ F.t i ≠ 7 ∧ F.t i ≠ 9

lemma rootIdentity (i : ι) :
    F.root i ^ 2 = 4-F.k i-7*F.root i := by
  unfold root; linarith only [F.value i]

-- Multiplication by the half-shifted eigenvalue preserves this module.
-- Thus one factor of two suffices to clear denominators at every power.
def linearForm (f : ι → ℝ) :=
  ∃ a b, F.represents a ∧ F.represents b ∧ ∀ i, f i = a i + b i*F.root i

lemma embed {f : ι → ℝ} (h : F.represents f) : F.linearForm f :=
  ⟨f,_,h,F.repConst 0,fun _ => by simp⟩

lemma addForms {f g : ι → ℝ} (u : F.linearForm f) (v : F.linearForm g) :
    F.linearForm (fun i => f i+g i) := by
  obtain ⟨_,_,a,b,e⟩ := u
  obtain ⟨_,_,c,d,h⟩ := v
  exact ⟨_,_,F.repAdd a c,F.repAdd b d,fun i => by dsimp only; rw [e,h]; ring⟩

lemma rootForm : F.linearForm F.root :=
  ⟨_,_,F.repConst 0,F.repConst 1,fun _ => by simp⟩

lemma mulForms (hk : F.represents F.k) {f g : ι → ℝ} (u : F.linearForm f)
    (v : F.linearForm g) : F.linearForm (fun i => f i*g i) := by
  obtain ⟨a,b,ha,hb,e⟩ := u
  obtain ⟨c,d,hc,hd,h⟩ := v
  have x := F.repAdd (F.repMul ha hc)
    (F.repMul (F.repMul hb hd) (F.repSub (F.repConst 4) hk))
  have y := F.repSub (F.repAdd (F.repMul ha hd) (F.repMul hb hc))
    (F.repMul (F.repConst 7) (F.repMul hb hd))
  refine ⟨_,_,x,y,fun i => ?_⟩
  dsimp only; rw [e,h]
  push_cast
  linear_combination b i * d i * F.rootIdentity i

lemma powForms (hk : F.represents F.k) {f : ι → ℝ} (u : F.linearForm f) (n : ℕ) :
    F.linearForm (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using F.embed (F.repConst 1)
  | succ n ih => simp only [pow_succ]; exact F.mulForms hk ih u

lemma twice (ht : F.represents F.t) {f : ι → ℝ} (u : F.linearForm f) :
    F.represents (fun i => 2 * f i) := by
  obtain ⟨a,b,ha,hb,e⟩ := u
  have w := F.repAdd (F.repMul (F.repConst 2) ha) (F.repMul hb (F.repSub ht (F.repConst 7)))
  convert w using 1
  funext i; rw [e]; unfold root; push_cast; ring

open Polynomial in
lemma polyForm (hk : F.represents F.k) (p : ℤ[X]) :
    F.linearForm (fun i => (p.map (Int.castRingHom ℝ)).eval (F.root i)) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using F.embed (F.repConst a)
  | add p q hp hq => simp only [Polynomial.map_add,eval_add]; exact F.addForms hp hq
  | monomial n a =>
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      eval_mul,eval_C,eval_pow,eval_X]
    exact F.mulForms hk (F.embed (F.repConst a)) (F.powForms hk F.rootForm (n+1))

lemma productNorm (ht : F.represents F.t) (hk : F.represents F.k)
    {f : ι → ℝ} (u : F.linearForm f) (nz : ∀ i ∈ F.rest, f i ≠ 0) :
    1 ≤ ∏ i ∈ F.rest, |f i| := by
  let g := fun i => F.k i * (F.t i - 7) * (F.t i - 9)
  have hg : F.represents g := by
    simpa [g] using F.repMul (F.repMul hk (F.repSub ht (F.repConst 7)))
      (F.repSub ht (F.repConst 9))
  have ne (i) : i ∈ F.rest ↔ g i ≠ 0 := by
    simp [rest,g,mul_eq_zero,sub_eq_zero,and_assoc]
  let c := ∏ i ∈ F.rest, |2*g i|
  have pos : 0 < c := prod_pos fun i hi => abs_pos.mpr
    (mul_ne_zero (by norm_num) ((ne i).mp hi))
  by_contra! h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr pos) h
  have a : F.represents (fun i => 2*g i*f i ^ n) := by
    simpa only [mul_assoc] using F.twice ht (F.mulForms hk (F.embed hg) (F.powForms hk u n))
  have b := F.productBound a F.rest
    (fun i hi => by rw [not_iff_not.mpr (ne i),not_not] at hi; rw [hi,mul_zero,zero_mul])
    (fun i hi => mul_ne_zero (mul_ne_zero (by norm_num) ((ne i).mp hi))
      (pow_ne_zero n (nz i hi)))
  have eq (i) : |2*g i*f i^n| = |2*g i| * |f i|^n := by rw [abs_mul,abs_pow]
  simp only [eq,prod_mul_distrib,prod_pow] at b
  rw [lt_div_iff₀ pos,mul_comm] at hn
  exact hn.not_ge b

end

noncomputable section
open Polynomial
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

theorem algebraicNorm (p : ℤ[X])
    (nz : ∀ i ∈ (joint G).rest, (p.map (Int.castRingHom ℝ)).eval ((joint G).root i) ≠ 0) :
    1 ≤ ∏ i ∈ (joint G).rest, |(p.map (Int.castRingHom ℝ)).eval ((joint G).root i)| := by
  have a : (joint G).represents (joint G).t := ⟨G.borderedAdjacency,(joint G).tu⟩
  have b : (joint G).represents (joint G).k := ⟨G.borderedDeficit,(joint G).ku⟩
  exact (joint G).productNorm a b ((joint G).polyForm b p) nz

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top.BasisData
