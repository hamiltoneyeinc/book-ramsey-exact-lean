module
public import LeapsInBounds.Proofs.BookRamsey915.Spectrum

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
structure Poly where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  scale : ℤ

def lower : Poly := ⟨-881675, 1240267418, 4968165, 38290694, -11060233, 2458939, 0, 10000000000⟩
def upperPoly : Poly := ⟨-411965, -1240342806, -1271347, -37784995, -6440823, -1207335, -785495, -10000000000⟩

def Valid (p : Poly) : Prop :=
  ∀ t k : ℝ, (17 ≤ t^2 ∧ t^2 ≤ 97) → 4*k = 65-t^2 →
    p.a + p.b*t + p.c*k + p.d*(t*k) + p.e*k^2 + p.f*(t*k^2) + p.g*k^3 ≤
      p.scale * (if 0 ≤ t then (1:ℝ) else -1)

private def step (a b w : ℤ) := a + min 0 b * w

private lemma advance (a b w : ℤ) (x v : ℝ) (lo : 0 ≤ x) (hi : x ≤ w)
    (h : (b:ℝ) ≤ v) : (step a b w : ℝ) ≤ a + v*x := by
  simp only [step,Int.cast_add,Int.cast_mul,Int.cast_min,Int.cast_zero]
  exact add_le_add le_rfl ((mul_le_mul_of_nonpos_left hi (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h) lo))

private def bottom (a b c d e f g w : ℤ) :=
  step a (step b (step c (step d (step e (step f g w) w) w) w) w) w

private lemma positive (a b c d e f g w : ℤ) (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ w)
    (h : 0 ≤ bottom a b c d e f g w) :
    0 ≤ (a:ℝ)+(b+(c+(d+(e+(f+g*x)*x)*x)*x)*x)*x := by
  refine le_trans (show (0:ℝ) ≤ bottom a b c d e f g w by exact_mod_cast h) ?_
  unfold bottom
  repeat' refine advance _ _ _ _ _ lo hi ?_
  exact le_rfl

-- Shift the polynomial in 1000 t to the left endpoint of each interval.
private def shift (a b c d e f g l w : ℤ) :=
  bottom (a+b*l+c*l^2+d*l^3+e*l^4+f*l^5+g*l^6)
    (b+2*c*l+3*d*l^2+4*e*l^3+5*f*l^4+6*g*l^5)
    (c+3*d*l+6*e*l^2+10*f*l^3+15*g*l^4)
    (d+4*e*l+10*f*l^2+20*g*l^3) (e+5*f*l+15*g*l^2) (f+6*g*l) g w

private lemma shift_ok (a b c d e f g l r : ℤ) (y : ℝ)
    (lo : l ≤ y) (hi : y ≤ r) (h : 0 ≤ shift a b c d e f g l (r-l)) :
    0 ≤ (a:ℝ)+b*y+c*y^2+d*y^3+e*y^4+f*y^5+g*y^6 := by
  unfold shift at h
  have t := positive _ _ _ _ _ _ _ _ (y-l) (by linarith) (by push_cast; linarith) h
  push_cast at t
  convert t using 1
  ring

private def interval (p : Poly) (s l r : ℤ) :=
  shift (1000^6*(64*(s-p.a)-16*65*p.c-4*65^2*p.e-65^3*p.g))
    (1000^5*(-64*p.b-16*65*p.d-4*65^2*p.f))
    (1000^4*(16*p.c+8*65*p.e+3*65^2*p.g))
    (1000^3*(16*p.d+8*65*p.f)) (1000^2*(-4*p.e-3*65*p.g))
    (-4000*p.f) p.g l (r-l)

private lemma interval_ok (p : Poly) (s l r : ℤ) (t k : ℝ)
    (lo : l ≤ 1000*t) (hi : 1000*t ≤ r) (eq : 4*k = 65-t^2)
    (h : 0 ≤ interval p s l r) :
    p.a + p.b*t + p.c*k + p.d*(t*k) + p.e*k^2 + p.f*(t*k^2) + p.g*k^3 ≤ (s:ℝ) := by
  unfold interval at h
  have pos := shift_ok _ _ _ _ _ _ _ l r _ lo hi h
  push_cast at pos
  rw [show k = (65-t^2)/4 by linarith]
  linarith only [pos]

private def chain (p : Poly) (s stop : ℤ) : ℤ → List ℤ → Bool
  | l, [] => decide (stop < l)
  | l, r :: rs => decide (0 ≤ interval p s l r) &&
      (decide (stop ≤ r) || chain p s stop r rs)

private lemma covered (p : Poly) (s stop l : ℤ) (ls : List ℤ) (t k : ℝ)
    (lo : l ≤ 1000*t) (hi : 1000*t ≤ stop) (eq : 4*k = 65-t^2)
    (h : chain p s stop l ls = true) :
    p.a + p.b*t + p.c*k + p.d*(t*k) + p.e*k^2 + p.f*(t*k^2) + p.g*k^3 ≤ (s:ℝ) := by
  induction ls generalizing l with
  | nil =>
    simp [chain] at h
    exact False.elim ((not_le.mpr h) (by exact_mod_cast lo.trans hi))
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases hr : 1000*t ≤ r
    · exact interval_ok p s l r t k lo hr eq h.1
    have rr : r < stop := by exact_mod_cast lt_of_lt_of_le (lt_of_not_ge hr) hi
    exact ih r (le_of_not_ge hr) (h.2.resolve_left (not_le_of_gt rr))

private lemma bands (p : Poly) (neg pos : List ℤ)
    (hn : chain p (-p.scale) (-4120) (-9850) neg = true)
    (hp : chain p p.scale 9850 4120 pos = true) : Valid p := by
  intro t k h eq
  split
  · simpa using covered _ _ _ _ _ t k (by norm_num; nlinarith [h.1]) (by norm_num; nlinarith [h.2]) eq hp
  · simpa using covered _ _ _ _ _ t k (by norm_num; nlinarith [h.2]) (by norm_num; nlinarith [h.1]) eq hn

theorem lower_valid : Valid lower := by
  apply bands _ [-9116, -8648, -8368, -8210, -8124, -8079, -8056, -8045, -8039, -8035, -8031, -5163, -4128, -4120] [5859, 6768, 7287, 7585, 7752, 7842, 7890, 7915, 7928, 7935, 7940, 9850] <;> decide +kernel

theorem upperPoly_valid : Valid upperPoly := by
  apply bands _ [-9073, -8509, -8285, -8196, -8154, -8134, -8124, -8118, -8114, -8060, -4120] [5853, 7019, 7511, 7733, 7845, 7902, 7931, 7946, 7956, 7968, 9850] <;> decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
