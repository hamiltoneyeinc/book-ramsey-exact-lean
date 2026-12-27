module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace LeapsInBounds.Proofs.BookRamsey915

structure BookGraph (N m n : ℕ) where
  A : Fin N → Fin N → ℤ
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  zero_one : ∀ i j, A i j = 0 ∨ A i j = 1
  red_book : ∀ i j, i ≠ j → A i j = 1 → (∑ k : Fin N, A i k * A k j) ≤ (m : ℤ) - 1
  blue_book : ∀ i j, i ≠ j → A i j = 0 →
    (∑ k : Fin N, if k ≠ i ∧ k ≠ j ∧ A i k = 0 ∧ A k j = 0 then (1 : ℤ) else 0) ≤ (n : ℤ) - 1

namespace BookGraph

variable {N m n : ℕ} (G : BookGraph N m n)

def deg (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j
def A2 (i j : Fin N) : ℤ := ∑ k : Fin N, G.A i k * G.A k j

/-- Exact pair book-deficit matrix `E i j ≥ 0` (`E i i = 0`). -/
def E (i j : Fin N) : ℤ :=
  if i = j then 0
  else if G.A i j = 1 then ((m : ℤ) - 1) - G.A2 i j
  else G.deg i + G.deg j - (N : ℤ) + (n : ℤ) + 1 - G.A2 i j

def w (i : Fin N) : ℤ := ∑ j : Fin N, G.E i j
def W : ℤ := ∑ i : Fin N, G.w i

-- Center-parameterized spectral/compass observables for ANY integer center `p`
def x (p : ℤ) (i : Fin N) : ℤ := G.deg i - p
def T (p : ℤ) : ℤ := ∑ i : Fin N, G.x p i
def Q (p : ℤ) : ℤ := ∑ i : Fin N, G.x p i ^ 2
def S (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j * G.x p j
def U (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j * G.x p j ^ 2
def R (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.E i j * G.x p j

def bC (_ : BookGraph N m n) (p : ℤ) : ℤ := 2 * p - (N : ℤ) + (n : ℤ) + 1
def aC (G : BookGraph N m n) (p : ℤ) : ℤ := G.bC p - (m : ℤ) + 1
def hC (G : BookGraph N m n) (p : ℤ) : ℤ := p - G.bC p
def cC (G : BookGraph N m n) (p : ℤ) : ℤ := (N : ℤ) * G.bC p - G.aC p * p + G.hC p - p ^ 2
def LC (G : BookGraph N m n) (p : ℤ) : ℤ := (N : ℤ) - G.aC p - 2 * p - 1

lemma A_sq (i j : Fin N) : G.A i j * G.A i j = G.A i j := by
  rcases G.zero_one i j with h | h <;> simp [h]

lemma A2_symm (i j : Fin N) : G.A2 i j = G.A2 j i := by
  simp only [A2]
  exact Finset.sum_congr rfl fun k _ => by rw [G.symm i k, G.symm k j]; ring

lemma E_symm (i j : Fin N) : G.E i j = G.E j i := by
  unfold E
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hij, ite_eq_right hji, G.symm i j, G.A2_symm i j]
    split_ifs <;> ring

lemma A2_diag (i : Fin N) : G.A2 i i = G.deg i := by
  simp only [A2, deg]
  exact Finset.sum_congr rfl fun k _ => by rw [G.symm k i, G.A_sq]

/-- Universal `A^2` matrix expansion for arbitrary `(N, m, n, p)`! -/
lemma A2_eq (p : ℤ) (i j : Fin N) :
    G.A2 i j = (G.bC p + G.x p i + G.x p j) - (G.aC p + G.x p i + G.x p j) * G.A i j
             + (if i = j then G.hC p - G.x p i else 0) - G.E i j := by
  by_cases hij : i = j
  · subst hij
    simp only [E, ↓reduceIte, G.A2_diag, G.loopless, x, bC, aC, hC]
    ring
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide, x, bC, aC]
      ring
    · simp only [E, hij, ↓reduceIte, h1, x, bC, aC]
      ring

/-- Universal nonnegativity of pair deficit `E i j ≥ 0` directly from `red_book` & `blue_book`! -/
lemma E_nonneg (i j : Fin N) : 0 ≤ G.E i j := by
  by_cases hij : i = j
  · simp [E, hij]
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide]
      have hterm : ∀ k : Fin N,
          (if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0) =
          if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j) := by
        intro k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · rcases G.zero_one i k with ha | ha <;> rcases G.zero_one k j with hb | hb <;>
              simp [hki, hkj, ha, hb]
      have hsum_blue :
          (∑ k : Fin N, if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0)
            = (N : ℤ) - 2 - G.deg i - G.deg j + G.A2 i j := by
        simp_rw [hterm]
        have hfull :
            ∑ k : Fin N, (1 - G.A i k) * (1 - G.A k j) = (N : ℤ) - G.deg i - G.deg j + G.A2 i j := by
          have hexp : ∀ k, (1 - G.A i k) * (1 - G.A k j) = 1 - G.A i k - G.A k j + G.A i k * G.A k j :=
            fun k => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hdegj : ∑ k : Fin N, G.A k j = G.deg j := by
            simp only [deg]; exact Finset.sum_congr rfl fun k _ => G.symm k j
          rw [hdegj]; rfl
        have hsplit :
            (∑ k : Fin N, (1 - G.A i k) * (1 - G.A k j)) =
            (∑ k : Fin N, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) +
            (∑ k : Fin N, if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        have hij_terms :
            (∑ k : Fin N, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) = 2 := by
          have hpair : ∀ k : Fin N,
              (if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) =
              (if k = i then (1 - G.A i i) * (1 - G.A i j) else 0) +
              (if k = j then (1 - G.A i j) * (1 - G.A j j) else 0) := by
            intro k
            by_cases h1 : k = i
            · subst h1; simp [hij]
            · by_cases h2 : k = j
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp [G.loopless, h0]
        linarith
      have hbb := G.blue_book i j hij h0
      linarith
    · simp only [E, hij, ↓reduceIte, h1]
      have hrb : G.A2 i j ≤ (m : ℤ) - 1 := G.red_book i j hij h1
      linarith

lemma w_nonneg (i : Fin N) : 0 ≤ G.w i :=
  Finset.sum_nonneg fun j _ => G.E_nonneg i j

/-- Universal Compass Row Identity: `w i = c + T + L * x_i - x_i^2 - 2 * S_i`. -/
theorem compass_row (p : ℤ) (i : Fin N) :
    G.w i = G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - 2 * G.S p i := by
  have hLHS : ∑ j : Fin N, G.A2 i j = p * p + p * G.x p i + G.S p i := by
    simp only [A2]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin N, (∑ j : Fin N, G.A i k * G.A k j) = G.A i k * (p + G.x p k) := by
      intro k
      rw [← Finset.mul_sum]
      change G.A i k * G.deg k = G.A i k * (p + (G.deg k - p))
      ring
    simp_rw [h1]
    have h2 : ∀ k : Fin N, G.A i k * (p + G.x p k) = p * G.A i k + G.A i k * G.x p k :=
      fun k => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    change p * G.deg i + G.S p i = p * p + p * (G.deg i - p) + G.S p i
    ring
  have hRHS : ∑ j : Fin N, G.A2 i j =
      (N : ℤ) * (G.bC p + G.x p i) + G.T p - (G.aC p + G.x p i) * (p + G.x p i)
      - G.S p i + (G.hC p - G.x p i) - G.w i := by
    simp_rw [G.A2_eq p]
    have hexp : ∀ j : Fin N,
        (G.bC p + G.x p i + G.x p j) - (G.aC p + G.x p i + G.x p j) * G.A i j +
          (if i = j then G.hC p - G.x p i else 0) - G.E i j =
        (G.bC p + G.x p i) + G.x p j - (G.aC p + G.x p i) * G.A i j - G.A i j * G.x p j +
          (if i = j then G.hC p - G.x p i else 0) - G.E i j := fun j => by ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
    have hdx : G.deg i = p + G.x p i := by simp [x]
    change (N : ℤ) * G.bC p + (N : ℤ) * G.x p i + G.T p - (G.aC p + G.x p i) * G.deg i - G.S p i
           + (G.hC p - G.x p i) - G.w i = _
    rw [hdx]; ring
  have hdef : G.cC p = (N : ℤ) * G.bC p - G.aC p * p + G.hC p - p ^ 2 := rfl
  have hLdef : G.LC p = (N : ℤ) - G.aC p - 2 * p - 1 := rfl
  linear_combination hRHS - hLHS - hdef - G.x p i * hLdef

/-- Universal Global Compass Identity: `W = N * c + (N + L - 2 * p) * T - 3 * Q`. -/
theorem compass_global (p : ℤ) :
    G.W = (N : ℤ) * G.cC p + ((N : ℤ) + G.LC p - 2 * p) * G.T p - 3 * G.Q p := by
  have hSsum : ∑ i : Fin N, G.S p i = p * G.T p + G.Q p := by
    simp only [S]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin N, (∑ i : Fin N, G.A i j * G.x p j) = (p + G.x p j) * G.x p j := by
      intro j
      rw [← Finset.sum_mul]
      have hd : ∑ i : Fin N, G.A i j = G.deg j := by
        simp only [deg]; exact Finset.sum_congr rfl fun i _ => G.symm i j
      rw [hd]; simp [x]
    simp_rw [h1]
    have h2 : ∀ j : Fin N, (p + G.x p j) * G.x p j = p * G.x p j + G.x p j ^ 2 := fun j => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hW : G.W = ∑ i : Fin N, (G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - 2 * G.S p i) :=
    Finset.sum_congr rfl fun i _ => G.compass_row p i
  rw [hW]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
  change (N : ℤ) * G.cC p + (N : ℤ) * G.T p + G.LC p * G.T p - G.Q p - 2 * (∑ i : Fin N, G.S p i) = _
  rw [hSsum]; ring

/-- Universal `(A^2 x)_i` Identity. -/
theorem A2x_identity (p : ℤ) (i : Fin N) :
    (∑ j : Fin N, G.A i j * G.S p j) =
      (G.bC p + G.x p i) * G.T p + G.Q p + (G.hC p - G.x p i) * G.x p i
      - (G.aC p + G.x p i) * G.S p i - G.U p i - G.R p i := by
  have hLHS : (∑ j : Fin N, G.A i j * G.S p j) = ∑ k : Fin N, G.A2 i k * G.x p k := by
    simp only [S, A2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS]
  simp_rw [G.A2_eq p]
  have hexp : ∀ k : Fin N,
      ((G.bC p + G.x p i + G.x p k) - (G.aC p + G.x p i + G.x p k) * G.A i k +
        (if i = k then G.hC p - G.x p i else 0) - G.E i k) * G.x p k =
      (G.bC p + G.x p i) * G.x p k + G.x p k ^ 2 - (G.aC p + G.x p i) * (G.A i k * G.x p k) -
        G.A i k * G.x p k ^ 2 + (if i = k then (G.hC p - G.x p i) * G.x p i else 0) - G.E i k * G.x p k := by
    intro k
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change (G.bC p + G.x p i) * G.T p + G.Q p - (G.aC p + G.x p i) * G.S p i - G.U p i
         + (G.hC p - G.x p i) * G.x p i - G.R p i = _
  ring

/-- Universal Master `2(Aw)_i` Identity for arbitrary `(N, m, n, p)`! -/
theorem two_Aw_identity (p : ℤ) (i : Fin N) :
    2 * (∑ j : Fin N, G.A i j * G.w j) =
      2 * (G.cC p + G.T p) * (p + G.x p i)
      - 4 * ((G.bC p + G.x p i) * G.T p + G.Q p + (G.hC p - G.x p i) * G.x p i)
      + 2 * G.U p i + 4 * G.R p i
      + (G.LC p + 2 * G.aC p + 2 * G.x p i) * (G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - G.w i) := by
  have hAw : (∑ j : Fin N, G.A i j * G.w j) =
      (G.cC p + G.T p) * G.deg i + G.LC p * G.S p i - G.U p i - 2 * (∑ j : Fin N, G.A i j * G.S p j) := by
    have h1 : ∀ j : Fin N,
        G.A i j * G.w j = (G.cC p + G.T p) * G.A i j + G.LC p * (G.A i j * G.x p j) -
          G.A i j * G.x p j ^ 2 - 2 * (G.A i j * G.S p j) := by
      intro j; rw [G.compass_row p j]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hA2x := G.A2x_identity p i
  have hrow := G.compass_row p i
  have hdx : G.deg i = p + G.x p i := by simp [x]
  rw [hAw, hA2x, hdx]
  linear_combination (G.LC p + 2 * G.aC p + 2 * G.x p i) * hrow

/-- Universal Commutator Identity: `[A, E]_{ij} = S_i - S_j + (x_i - x_j) * (A2_{ij} + A_{ij} - h)`. -/
theorem commutator_eq (p : ℤ) (i j : Fin N) :
    (∑ k : Fin N, (G.A i k * G.E k j - G.E i k * G.A k j)) =
      G.S p i - G.S p j + (G.x p i - G.x p j) * (G.A2 i j + G.A i j - G.hC p) := by
  -- Use `[A, A^2]_{ij} = 0`, i.e., `∑ k, A i k * A2 k j = ∑ k, A2 i k * A k j`!
  have hA3 : (∑ k : Fin N, G.A i k * G.A2 k j) = ∑ k : Fin N, G.A2 i k * G.A k j := by
    simp only [A2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  -- Expand LHS = ∑ k, A i k * A2 k j via `A2_eq p k j`:
  have hL : (∑ k : Fin N, G.A i k * G.A2 k j) =
      (G.bC p + G.x p j) * (p + G.x p i) + G.S p i
      - (G.aC p + G.x p j) * G.A2 i j - (∑ k : Fin N, G.A i k * G.x p k * G.A k j)
      + G.A i j * (G.hC p - G.x p j) - (∑ k : Fin N, G.A i k * G.E k j) := by
    have hexp : ∀ k : Fin N, G.A i k * G.A2 k j =
        (G.bC p + G.x p j) * G.A i k + G.A i k * G.x p k
        - (G.aC p + G.x p j) * (G.A i k * G.A k j) - G.A i k * G.x p k * G.A k j
        + (if k = j then G.A i j * (G.hC p - G.x p j) else 0) - G.A i k * G.E k j := by
      intro k; rw [G.A2_eq p k j]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdi : G.deg i = p + G.x p i := by simp [x]
    change (G.bC p + G.x p j) * G.deg i + G.S p i - (G.aC p + G.x p j) * G.A2 i j
           - (∑ k, G.A i k * G.x p k * G.A k j) + G.A i j * (G.hC p - G.x p j)
           - (∑ k, G.A i k * G.E k j) = _
    rw [hdi]
  -- Expand RHS = ∑ k, A2 i k * A k j via `A2_eq p i k`:
  have hR : (∑ k : Fin N, G.A2 i k * G.A k j) =
      (G.bC p + G.x p i) * (p + G.x p j) + G.S p j
      - (G.aC p + G.x p i) * G.A2 i j - (∑ k : Fin N, G.A i k * G.x p k * G.A k j)
      + G.A i j * (G.hC p - G.x p i) - (∑ k : Fin N, G.E i k * G.A k j) := by
    have hexp : ∀ k : Fin N, G.A2 i k * G.A k j =
        (G.bC p + G.x p i) * G.A k j + G.A j k * G.x p k
        - (G.aC p + G.x p i) * (G.A i k * G.A k j) - G.A i k * G.x p k * G.A k j
        + (if i = k then G.A i j * (G.hC p - G.x p i) else 0) - G.E i k * G.A k j := by
      intro k; rw [G.A2_eq p i k, G.symm j k]
      by_cases hik : i = k
      · subst hik; simp; ring
      · simp [hik]; ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdj : ∑ k : Fin N, G.A k j = p + G.x p j := by
      have : ∑ k : Fin N, G.A k j = G.deg j := Finset.sum_congr rfl fun k _ => G.symm k j
      rw [this]; simp [x]
    change (G.bC p + G.x p i) * (∑ k, G.A k j) + G.S p j - (G.aC p + G.x p i) * G.A2 i j
           - (∑ k, G.A i k * G.x p k * G.A k j) + G.A i j * (G.hC p - G.x p i)
           - (∑ k, G.E i k * G.A k j) = _
    rw [hdj]
  rw [Finset.sum_sub_distrib]
  have hhdef : G.hC p = p - G.bC p := rfl
  linear_combination hL - hR - hA3 + (G.x p i - G.x p j) * hhdef
end BookGraph
end LeapsInBounds.Proofs.BookRamsey915
