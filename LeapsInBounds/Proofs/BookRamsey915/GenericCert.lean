module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.GenericCert

/-- An upper bound for a group of columns, with its multiplicity in the profile. -/
structure Group (α : Type) where
  size : ℕ
  bound : ℤ
  columns : List α

def check {α : Type} (score : α → ℤ) (g : Group α) : Bool :=
  g.columns.all fun col => decide (score col ≤ g.bound)

def cost {α : Type} (groups : List (Group α)) : ℤ :=
  (groups.map fun g => (g.size : ℤ) * g.bound).sum

theorem checked {α : Type} {score : α → ℤ} {g : Group α}
    (h : check score g = true) {x : α} (hx : x ∈ g.columns) : score x ≤ g.bound :=
  of_decide_eq_true (List.all_eq_true.mp h x hx)

/-- The selected columns may repeat, including repetitions inside a type pair. -/
inductive Selection {α : Type} (score : α → ℤ) : List (Group α) → ℤ → Prop
  | nil : Selection score [] 0
  | cons {g : Group α} {gs rest} (xs : List α) (size : xs.length = g.size)
      (mem : ∀ x ∈ xs, x ∈ g.columns) (tail : Selection score gs rest) :
      Selection score (g :: gs) ((xs.map score).sum + rest)

theorem capped {α : Type} {score : α → ℤ} {gs : List (Group α)} {total : ℤ}
    (sel : Selection score gs total) (h : gs.all (check score) = true) :
    total ≤ cost gs := by
  induction sel with
  | nil => simp [cost]
  | @cons g gs rest xs size mem tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have cap (ys : List α) (hy : ∀ x ∈ ys, x ∈ g.columns) :
        (ys.map score).sum ≤ (ys.length : ℤ) * g.bound := by
      induction ys with
      | nil => simp
      | cons x ys ysih =>
        have a := checked h.1 (hy x (by simp))
        have b := ysih fun y hy' => hy y (by simp [hy'])
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith
    have b := cap xs mem
    rw [size] at b
    simpa only [cost,List.map_cons,List.sum_cons] using add_le_add b (ih h.2)

/-- The spectral masses can be irrational. Only their sum and the integer scale
of the upper bound enter the final margin. -/
theorem separate {α ι : Type} [Fintype ι] (N : ℕ) {score : α → ℤ}
    {gs : List (Group α)} {total rhs den node : ℤ}
    (sel : Selection score gs total) (h : gs.all (check score) = true)
    (hd : 0 < den) (mass value : ι → ℝ) (pos : ∀ i, 0 ≤ mass i)
    (norm : ∑ i, mass i = (N : ℝ) + 1)
    (cap : ∀ i, (den : ℝ) * value i ≤ node)
    (feasible : (rhs : ℝ) ≤ total + ∑ i, mass i * value i)
    (gap : den * (cost gs - rhs) + ((N : ℤ) + 1) * node < 0) : False := by
  have b := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cap i) (pos i)
  simp_rw [mul_left_comm (mass _) (den : ℝ)] at b
  rw [← mul_sum,← sum_mul,norm] at b
  have w : (total : ℝ) ≤ cost gs := by exact_mod_cast capped sel h
  have g : (den : ℝ) * (cost gs - (rhs : ℝ)) + ((N : ℝ)+1) * node < 0 := by
    exact_mod_cast gap
  have d : 0 ≤ (den : ℝ) := by exact_mod_cast hd.le
  linarith only [g,b,mul_le_mul_of_nonneg_left (feasible.trans
    (add_le_add_left w _)) d]

/-- Half-open finite interval, with the offset kept out of the recursion. -/
def visit (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && visit p lo n

theorem visited {lo len i : ℕ} {p : ℕ → Bool}
    (h : visit p lo len = true) (a : lo ≤ i) (b : i < lo+len) : p i = true := by
  induction len with
  | zero => omega
  | succ n ih =>
    rw [visit,Bool.and_eq_true] at h
    by_cases e : i = lo+n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

/-- Enumerate nondecreasing partitions without trying prefixes that leave
too much or too little mass for the remaining entries. -/
def partitions (hi : ℕ) (accept : List ℕ → Bool) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, total, _, acc => decide (total ≠ 0) || accept acc
  | n+1, total, lo, acc =>
    let l := max lo (total - n*hi)
    visit (fun i => partitions hi accept n (total-i) i (i::acc))
      l (min hi (total/(n+1)) + 1 - l)

private lemma sumBounds (lo hi : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    xs.length*lo ≤ xs.sum ∧ xs.sum ≤ xs.length*hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem covered {hi : ℕ} {p : List ℕ → Bool} (xs : List ℕ) (lo : ℕ) (acc : List ℕ)
    (ord : xs.Pairwise (· ≤ ·)) (range : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (h : partitions hi p xs.length xs.sum lo acc = true) : p (xs.reverse ++ acc) = true := by
  induction xs generalizing lo acc with
  | nil => simpa [partitions] using h
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    have a := range x (by simp)
    have b (y) (hy : y ∈ xs) : x ≤ y ∧ y ≤ hi :=
      ⟨le y hy,(range y (by simp [hy])).2⟩
    obtain ⟨l,u⟩ := sumBounds x hi xs b
    have div : x ≤ (x+xs.sum)/(xs.length+1) := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm,Nat.succ_mul]
      omega
    simp only [List.length_cons,List.sum_cons,partitions] at h
    have e := visited (i := x) h (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    simpa using ih x (x::acc) tail b e

end LeapsInBounds.Proofs.BookRamsey915.GenericCert
