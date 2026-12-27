module
public import LeapsInBounds.Proofs.BookRamsey915.LogBounds

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Grid
open Bernstein LogBounds Real

set_option maxHeartbeats 1500000

/-- A nonnegative multiple of log₂ |pX² + qX + c|, evaluated at X = (t-7)/2. -/
structure Term where
  p : ℤ
  q : ℤ
  c : ℤ
  weight : ℕ

noncomputable def Term.eval (f : Term) (t : ℝ) :=
  f.p * ((t-7)/2)^2 + f.q * ((t-7)/2) + f.c

def polar (f : Term) (l r : ℤ) :=
  f.p*(l-224)*(r-224) + 32*f.q*(l+r-448) + 4096*f.c

structure Hint where
  z : ℤ
  left : ℤ
  right : ℤ

def valid (l r : ℤ) (f : Term) (b : Hint) :=
  test (polar f l l) (polar f l r) (polar f r r) 4096 b.z b.left b.right

theorem valid_sound (l r : ℤ) (f : Term) (b : Hint) (u v t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (x : 32*t = u*l + v*r) (nz : f.eval t ≠ 0) (h : valid l r f b = true) :
    4096*(log |f.eval t| / log 2) ≤ u*b.left+v*b.right := by
  have y : (t-7)/2 = (u*(l-224)+v*(r-224))/64 := by linarith
  have a : quad (polar f l l) (polar f l r) (polar f r r) u v / (4096:ℝ) = f.eval t := by
    unfold Term.eval
    rw [y]
    unfold quad polar
    push_cast
    linear_combination ((f.q:ℝ)*(u*(l-224)+v*(r-224))/64 + f.c*(u+v+1))*e
  have n : quad (polar f l l) (polar f l r) (polar f r r) u v ≠ 0 := by
    intro w
    rw [w,zero_div] at a
    exact nz a.symm
  have z := test_sound hu hv e n h
  rw [← mul_div_assoc,div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2)),← a]
  push_cast at z
  exact z

noncomputable def logs (t : ℝ) : List Term → ℝ
  | [] => 0
  | f::fs => f.weight*(log |f.eval t| / log 2) + logs t fs

def verify (l r : ℤ) : List Term → List Hint → Bool
  | [], [] => true
  | f::fs, b::bs => valid l r f b && verify l r fs bs
  | _, _ => false

def endpoint (side : Hint → ℤ) : List Term → List Hint → ℤ
  | f::fs, b::bs => f.weight*side b + endpoint side fs bs
  | _, _ => 0

lemma majorant {l r : ℤ} {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (x : 32*t = u*l + v*r) (fs : List Term) (bs : List Hint)
    (nz : ∀ f ∈ fs, Term.eval f t ≠ 0) (h : verify l r fs bs = true) :
    4096*logs t fs ≤ u*endpoint Hint.left fs bs + v*endpoint Hint.right fs bs := by
  induction fs generalizing bs with
  | nil => simp [logs,endpoint]
  | cons f fs ih =>
    cases bs with
    | nil => simp [verify] at h
    | cons b bs =>
      rw [verify,Bool.and_eq_true] at h
      have m := valid_sound _ _ _ _ _ _ _ hu hv e x (nz f (by simp)) h.1
      have w := ih bs (fun g hg => nz g (by simp [hg])) h.2
      rw [logs,endpoint,endpoint]
      push_cast
      linarith only [w,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) f.weight)]

structure Segment where
  stop : ℤ
  hints : List Hint

def scale : ℤ := 280*256*32^8/4096

def slab (s cap l : ℤ) (fs : List Term) (ps : List Moments) (seg : Segment) : Bool :=
  let r := seg.stop
  let L := cap - scale * endpoint Hint.left fs seg.hints
  let R := cap - scale * endpoint Hint.right fs seg.hints
  verify l r fs seg.hints && ps.all fun p => Degree8.interval (power s p) l r L R

theorem interpolate {l r : ℤ} {x : ℝ} (lo : l ≤ x) (hi : x ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ x = u*l + v*r := by
  rcases (lo.trans hi).eq_or_lt with a|a
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith⟩
  have pos := sub_pos.mpr a
  exact ⟨(r-x)/(r-l),(x-l)/(r-l),div_nonneg (sub_nonneg.mpr hi) pos.le,
    div_nonneg (sub_nonneg.mpr lo) pos.le,by rw [← add_div]; field_simp; ring,
    by field_simp; ring⟩

theorem slab_sound {s cap l : ℤ} {fs : List Term} {ps : List Moments} {seg : Segment}
    (h : slab s cap l fs ps seg = true) {p : Moments} (hp : p ∈ ps)
    {t k : ℝ} (eq : 4*k = s-t^2) (lo : l ≤ 32*t) (hi : 32*t ≤ seg.stop)
    (nz : ∀ f ∈ fs, Term.eval f t ≠ 0) :
    (den:ℝ) * (value p t k + logs t fs) ≤ cap := by
  obtain ⟨u,v,hu,hv,e,x⟩ := interpolate lo hi
  simp only [slab,Bool.and_eq_true,List.all_eq_true] at h
  have b := Degree8.interval_sound _ _ _ _ _ u v hu hv e (h.2 p hp)
  rw [← x,power_eval s p t k eq] at b
  have a := majorant hu hv e x _ _ nz h.1
  push_cast at b
  norm_num [scale,den] at b ⊢
  linarith only [b,a,congrArg (fun y : ℝ => y*cap) e]

def chain (s cap stop : ℤ) (fs : List Term) (ps : List Moments) : ℤ → List Segment → Bool
  | _, [] => false
  | l, seg::segs => slab s cap l fs ps seg &&
      (decide (stop ≤ seg.stop) || chain s cap stop fs ps seg.stop segs)

theorem covered {s cap stop : ℤ} {fs : List Term} {ps : List Moments}
    {l : ℤ} {segs : List Segment} (h : chain s cap stop fs ps l segs = true)
    {p : Moments} (hp : p ∈ ps) {t k : ℝ} (eq : 4*k = s-t^2)
    (lo : l ≤ 32*t) (hi : 32*t ≤ stop) (nz : ∀ f ∈ fs, Term.eval f t ≠ 0) :
    (den:ℝ) * (value p t k + logs t fs) ≤ cap := by
  induction segs generalizing l with
  | nil => simp [chain] at h
  | cons seg segs ih =>
    simp only [chain,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases b : 32*t ≤ seg.stop
    · exact slab_sound h.1 hp eq lo b nz
    have r : seg.stop < stop := by exact_mod_cast lt_of_not_ge b |>.trans_le hi
    exact ih (h.2.resolve_left (not_le_of_gt r)) (le_of_not_ge b)

def chain6 (s cap stop : ℤ) (ps : List Moments) : ℤ → List ℤ → Bool
  | _, [] => false
  | l, r::rs => (ps.all fun p => decide (p.h = 0 ∧ p.i = 0) &&
      Degree6.interval (power6 s p) l r cap cap) &&
      (decide (stop ≤ r) || chain6 s cap stop ps r rs)

theorem covered6 {s cap stop l : ℤ} {ps : List Moments} {rs : List ℤ}
    (h : chain6 s cap stop ps l rs = true) {p : Moments} (hp : p ∈ ps)
    {t k : ℝ} (eq : 4*k = s-t^2) (lo : l ≤ 4*t) (hi : 4*t ≤ stop) :
    (den6:ℝ) * value p t k ≤ cap := by
  induction rs generalizing l with
  | nil => simp [chain6] at h
  | cons r rs ih =>
    simp only [chain6,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    by_cases b : 4*t ≤ r
    · obtain ⟨u,v,hu,hv,e,x⟩ := interpolate lo b
      obtain ⟨⟨a,c⟩,d⟩ := h.1 p hp
      have m := Degree6.interval_sound _ _ _ _ _ u v hu hv e d
      rwa [← x,power6_eval s p t k eq a c,← add_mul,e,one_mul] at m
    have z : r < stop := by exact_mod_cast lt_of_not_ge b |>.trans_le hi
    exact ih (h.2.resolve_left (not_le_of_gt z)) (le_of_not_ge b)

end LeapsInBounds.Proofs.BookRamsey915.Grid
