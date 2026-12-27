module
public import LeapsInBounds.Proofs.BookRamsey915.Graph

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

namespace Thirteen

def slope (b m z : ℤ) := if b = 0 then max 9 (7 + min m z) else 17
def rate (b m z : ℤ) := max (7 * slope b m z) (if z ≤ 4 then 63 else 81)
def base (c b u m : ℤ) := m*(m+7) - 32 - 10*b - c - 6*u

private def upto (test : ℤ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => test n && upto test n

private lemma checked {test : ℤ → Bool} {n : ℕ} (h : upto test n = true) (i : ℤ)
    (lo : 0 ≤ i) (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    by_cases v : i = n
    · exact v.symm ▸ h.1
    exact ih h.2 (by omega)

private def valid (c b u m : ℤ) : Bool :=
  let z := c+u-8-2*b-m
  let top := base c b u m + slope b m z * z
  let scaled := 7 * base c b u m + rate b m z * z
  decide (0 ≤ z ∧ 0 ≤ top ∧ (b = 0 → m > 0 →
    8 + 2*(m+2) - u + max 0 (2*(m+2) - top) ≤ 36 - 2*(m+2)) →
    2*(129*(50-2*min c 13) - 16*168 - 4*(42-2*b)) <
      45*(36+b-c-scaled/14) + (if u = 0 then 0 else 145) + 61*u)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem table :
    upto (fun c => decide (c = 0) || upto (fun b =>
      decide (c < 3*b ∨ (c = 15 ∧ b ≤ 2)) || upto (fun u =>
        decide (65 < c*(u+2) ∨ c+u < 8+2*b) || upto (valid c b u) 7) 14) 6) 16 = true := by
  decide +kernel

theorem impossible (c b u m z f w : ℤ)
    (hc : 1 ≤ c ∧ c ≤ 15) (hb : 0 ≤ b ∧ 3*b ≤ c) (hu : 0 ≤ u ∧ u ≤ 13)
    (thin : c*(u+2) ≤ 65) (hm : 0 ≤ m ∧ m ≤ 6) (hz : 0 ≤ z)
    (eq : z = c+u-8-2*b-m) (last : c = 15 → 3 ≤ b)
    (nn : 0 ≤ w) (cross : w ≤ base c b u m + slope b m z * z)
    (row : b = 0 → m > 0 →
      8 + 2*(m+2) - u + max 0 (2*(m+2) - w) ≤ 36 - 2*(m+2))
    (hit : 14*(36+b-c-f) ≤ 7 * base c b u m + rate b m z * z)
    (trace : 45*f + (if u = 0 then 0 else 145) + 61*u ≤
      2*(129*(50-2*min c 13) - 16*168 - 4*(42-2*b))) : False := by
  have a := checked table c (by omega) (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  have d := checked (a.resolve_left (by omega)) b (by omega) (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at d
  have e := checked (d.resolve_left (by omega)) u (by omega) (by omega)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at e
  have t := checked (e.resolve_left (by omega)) m (by omega) (by omega)
  unfold valid at t
  dsimp only at t
  rw [← eq,decide_eq_true_eq] at t
  have r := t ⟨hz,by omega,fun x y => by have := row x y; omega⟩
  omega

end Thirteen

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
