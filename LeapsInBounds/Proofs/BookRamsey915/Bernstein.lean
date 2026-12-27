module
public import LeapsInBounds.Proofs.BookRamsey915.GenericCert
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Bernstein

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Degree6

structure Power where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ

noncomputable def eval (c : Power) (x : ℝ) : ℝ := c.a0 + c.a1*x + c.a2*x^2 + c.a3*x^3 + c.a4*x^4 + c.a5*x^5 + c.a6*x^6

def shift (c : Power) (l w : ℤ) : Power :=
  ⟨(c.a0 + c.a1*l + c.a2*l^2 + c.a3*l^3 + c.a4*l^4 + c.a5*l^5 + c.a6*l^6),
   (c.a1 + 2*c.a2*l + 3*c.a3*l^2 + 4*c.a4*l^3 + 5*c.a5*l^4 + 6*c.a6*l^5)*w,
   (c.a2 + 3*c.a3*l + 6*c.a4*l^2 + 10*c.a5*l^3 + 15*c.a6*l^4)*w^2,
   (c.a3 + 4*c.a4*l + 10*c.a5*l^2 + 20*c.a6*l^3)*w^3,
   (c.a4 + 5*c.a5*l + 15*c.a6*l^2)*w^4,
   (c.a5 + 6*c.a6*l)*w^5,
   (c.a6)*w^6⟩

theorem shift_eval (c : Power) (l w : ℤ) (v : ℝ) :
    eval (shift c l w) v = eval c (l + w*v) := by
  unfold shift eval
  dsimp only
  push_cast
  ring

/-- Each control is multiplied by 60, the lcm of the binomial coefficients. -/
def controls (c : Power) : Power :=
  ⟨60*c.a0,
   60*c.a0 + 10*c.a1,
   60*c.a0 + 20*c.a1 + 4*c.a2,
   60*c.a0 + 30*c.a1 + 12*c.a2 + 3*c.a3,
   60*c.a0 + 40*c.a1 + 24*c.a2 + 12*c.a3 + 4*c.a4,
   60*c.a0 + 50*c.a1 + 40*c.a2 + 30*c.a3 + 20*c.a4 + 10*c.a5,
   60*c.a0 + 60*c.a1 + 60*c.a2 + 60*c.a3 + 60*c.a4 + 60*c.a5 + 60*c.a6⟩

noncomputable def blend (c : Power) (u v : ℝ) : ℝ :=
    u^6*c.a0 +
    6*u^5*v*c.a1 +
    15*u^4*v^2*c.a2 +
    20*u^3*v^3*c.a3 +
    15*u^2*v^4*c.a4 +
    6*u*v^5*c.a5 +
    v^6*c.a6

private theorem blend_eval (c : Power) (u v : ℝ) (e : u+v = 1) :
    blend (controls c) u v = 60 * eval c v := by
  calc
    _ = 60 * (c.a0*(u+v)^6 + c.a1*v*(u+v)^5 + c.a2*v^2*(u+v)^4 + c.a3*v^3*(u+v)^3 + c.a4*v^4*(u+v)^2 + c.a5*v^5*(u+v) + c.a6*v^6) := by
      unfold blend controls
      dsimp only
      push_cast
      ring
    _ = _ := by simp [e,eval]

def test (c : Power) (L R : ℤ) : Bool :=
  let b := controls c
  decide (6*b.a0 ≤ 6*L + 0*R ∧
          6*b.a1 ≤ 5*L + 1*R ∧
          6*b.a2 ≤ 4*L + 2*R ∧
          6*b.a3 ≤ 3*L + 3*R ∧
          6*b.a4 ≤ 2*L + 4*R ∧
          6*b.a5 ≤ 1*L + 5*R ∧
          6*b.a6 ≤ 0*L + 6*R)

private theorem test_sound (c : Power) (L R : ℤ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (h : test c L R = true) :
    60 * eval c v ≤ u * L + v * R := by
  rw [← blend_eval c u v e]
  let b := controls c
  unfold test at h
  have hh : (6:ℝ)*b.a0 ≤ 6*(L:ℝ) + 0*(R:ℝ) ∧
      (6:ℝ)*b.a1 ≤ 5*(L:ℝ) + 1*(R:ℝ) ∧
      (6:ℝ)*b.a2 ≤ 4*(L:ℝ) + 2*(R:ℝ) ∧
      (6:ℝ)*b.a3 ≤ 3*(L:ℝ) + 3*(R:ℝ) ∧
      (6:ℝ)*b.a4 ≤ 2*(L:ℝ) + 4*(R:ℝ) ∧
      (6:ℝ)*b.a5 ≤ 1*(L:ℝ) + 5*(R:ℝ) ∧
      (6:ℝ)*b.a6 ≤ 0*(L:ℝ) + 6*(R:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hh
  have eq : 6 * (u * (L:ℝ) + v * (R:ℝ)) =
    u^6*(6*(L:ℝ) + 0*(R:ℝ)) +
    6*u^5*v*(5*(L:ℝ) + 1*(R:ℝ)) +
    15*u^4*v^2*(4*(L:ℝ) + 2*(R:ℝ)) +
    20*u^3*v^3*(3*(L:ℝ) + 3*(R:ℝ)) +
    15*u^2*v^4*(2*(L:ℝ) + 4*(R:ℝ)) +
    6*u*v^5*(1*(L:ℝ) + 5*(R:ℝ)) +
    v^6*(0*(L:ℝ) + 6*(R:ℝ)) := by
    calc
      _ = 6 * (u * (L:ℝ) + v * (R:ℝ)) * (u+v)^5 := by rw [e,one_pow,mul_one]
      _ = _ := by ring
  change blend b u v ≤ _
  unfold blend
  linarith only [eq,
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ u^6 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ u^5*v by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ u^4*v^2 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ u^3*v^3 by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ u^2*v^4 by positivity),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ u*v^5 by positivity),
    mul_le_mul_of_nonneg_left h6 (show 0 ≤ v^6 by positivity)]

def interval (c : Power) (l r L R : ℤ) : Bool := test (shift c l (r-l)) L R

theorem interval_sound (c : Power) (l r L R : ℤ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (h : interval c l r L R = true) :
    60 * eval c (u*l + v*r) ≤ u*L + v*R := by
  have a := test_sound _ _ _ _ _ hu hv e h
  rw [shift_eval,Int.cast_sub,show (l:ℝ) + (r-l)*v = u*l + v*r by
    linear_combination -(l:ℝ)*e] at a
  exact a

end Degree6

namespace Degree8

structure Power where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ

noncomputable def eval (c : Power) (x : ℝ) : ℝ := c.a0 + c.a1*x + c.a2*x^2 + c.a3*x^3 + c.a4*x^4 + c.a5*x^5 + c.a6*x^6 + c.a7*x^7 + c.a8*x^8

def shift (c : Power) (l w : ℤ) : Power :=
  ⟨(c.a0 + c.a1*l + c.a2*l^2 + c.a3*l^3 + c.a4*l^4 + c.a5*l^5 + c.a6*l^6 + c.a7*l^7 + c.a8*l^8),
   (c.a1 + 2*c.a2*l + 3*c.a3*l^2 + 4*c.a4*l^3 + 5*c.a5*l^4 + 6*c.a6*l^5 + 7*c.a7*l^6 + 8*c.a8*l^7)*w,
   (c.a2 + 3*c.a3*l + 6*c.a4*l^2 + 10*c.a5*l^3 + 15*c.a6*l^4 + 21*c.a7*l^5 + 28*c.a8*l^6)*w^2,
   (c.a3 + 4*c.a4*l + 10*c.a5*l^2 + 20*c.a6*l^3 + 35*c.a7*l^4 + 56*c.a8*l^5)*w^3,
   (c.a4 + 5*c.a5*l + 15*c.a6*l^2 + 35*c.a7*l^3 + 70*c.a8*l^4)*w^4,
   (c.a5 + 6*c.a6*l + 21*c.a7*l^2 + 56*c.a8*l^3)*w^5,
   (c.a6 + 7*c.a7*l + 28*c.a8*l^2)*w^6,
   (c.a7 + 8*c.a8*l)*w^7,
   (c.a8)*w^8⟩

theorem shift_eval (c : Power) (l w : ℤ) (v : ℝ) :
    eval (shift c l w) v = eval c (l + w*v) := by
  unfold shift eval
  dsimp only
  push_cast
  ring

/-- Each control is multiplied by 280, the lcm of the binomial coefficients. -/
def controls (c : Power) : Power :=
  ⟨280*c.a0,
   280*c.a0 + 35*c.a1,
   280*c.a0 + 70*c.a1 + 10*c.a2,
   280*c.a0 + 105*c.a1 + 30*c.a2 + 5*c.a3,
   280*c.a0 + 140*c.a1 + 60*c.a2 + 20*c.a3 + 4*c.a4,
   280*c.a0 + 175*c.a1 + 100*c.a2 + 50*c.a3 + 20*c.a4 + 5*c.a5,
   280*c.a0 + 210*c.a1 + 150*c.a2 + 100*c.a3 + 60*c.a4 + 30*c.a5 + 10*c.a6,
   280*c.a0 + 245*c.a1 + 210*c.a2 + 175*c.a3 + 140*c.a4 + 105*c.a5 + 70*c.a6 + 35*c.a7,
   280*c.a0 + 280*c.a1 + 280*c.a2 + 280*c.a3 + 280*c.a4 + 280*c.a5 + 280*c.a6 + 280*c.a7 + 280*c.a8⟩

noncomputable def blend (c : Power) (u v : ℝ) : ℝ :=
    u^8*c.a0 +
    8*u^7*v*c.a1 +
    28*u^6*v^2*c.a2 +
    56*u^5*v^3*c.a3 +
    70*u^4*v^4*c.a4 +
    56*u^3*v^5*c.a5 +
    28*u^2*v^6*c.a6 +
    8*u*v^7*c.a7 +
    v^8*c.a8

private theorem blend_eval (c : Power) (u v : ℝ) (e : u+v = 1) :
    blend (controls c) u v = 280 * eval c v := by
  calc
    _ = 280 * (c.a0*(u+v)^8 + c.a1*v*(u+v)^7 + c.a2*v^2*(u+v)^6 + c.a3*v^3*(u+v)^5 + c.a4*v^4*(u+v)^4 + c.a5*v^5*(u+v)^3 + c.a6*v^6*(u+v)^2 + c.a7*v^7*(u+v) + c.a8*v^8) := by
      unfold blend controls
      dsimp only
      push_cast
      ring
    _ = _ := by simp [e,eval]

def test (c : Power) (L R : ℤ) : Bool :=
  let b := controls c
  decide (8*b.a0 ≤ 8*L + 0*R ∧
          8*b.a1 ≤ 7*L + 1*R ∧
          8*b.a2 ≤ 6*L + 2*R ∧
          8*b.a3 ≤ 5*L + 3*R ∧
          8*b.a4 ≤ 4*L + 4*R ∧
          8*b.a5 ≤ 3*L + 5*R ∧
          8*b.a6 ≤ 2*L + 6*R ∧
          8*b.a7 ≤ 1*L + 7*R ∧
          8*b.a8 ≤ 0*L + 8*R)

private theorem test_sound (c : Power) (L R : ℤ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (h : test c L R = true) :
    280 * eval c v ≤ u * L + v * R := by
  rw [← blend_eval c u v e]
  let b := controls c
  unfold test at h
  have hh : (8:ℝ)*b.a0 ≤ 8*(L:ℝ) + 0*(R:ℝ) ∧
      (8:ℝ)*b.a1 ≤ 7*(L:ℝ) + 1*(R:ℝ) ∧
      (8:ℝ)*b.a2 ≤ 6*(L:ℝ) + 2*(R:ℝ) ∧
      (8:ℝ)*b.a3 ≤ 5*(L:ℝ) + 3*(R:ℝ) ∧
      (8:ℝ)*b.a4 ≤ 4*(L:ℝ) + 4*(R:ℝ) ∧
      (8:ℝ)*b.a5 ≤ 3*(L:ℝ) + 5*(R:ℝ) ∧
      (8:ℝ)*b.a6 ≤ 2*(L:ℝ) + 6*(R:ℝ) ∧
      (8:ℝ)*b.a7 ≤ 1*(L:ℝ) + 7*(R:ℝ) ∧
      (8:ℝ)*b.a8 ≤ 0*(L:ℝ) + 8*(R:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hh
  have eq : 8 * (u * (L:ℝ) + v * (R:ℝ)) =
    u^8*(8*(L:ℝ) + 0*(R:ℝ)) +
    8*u^7*v*(7*(L:ℝ) + 1*(R:ℝ)) +
    28*u^6*v^2*(6*(L:ℝ) + 2*(R:ℝ)) +
    56*u^5*v^3*(5*(L:ℝ) + 3*(R:ℝ)) +
    70*u^4*v^4*(4*(L:ℝ) + 4*(R:ℝ)) +
    56*u^3*v^5*(3*(L:ℝ) + 5*(R:ℝ)) +
    28*u^2*v^6*(2*(L:ℝ) + 6*(R:ℝ)) +
    8*u*v^7*(1*(L:ℝ) + 7*(R:ℝ)) +
    v^8*(0*(L:ℝ) + 8*(R:ℝ)) := by
    calc
      _ = 8 * (u * (L:ℝ) + v * (R:ℝ)) * (u+v)^7 := by rw [e,one_pow,mul_one]
      _ = _ := by ring
  change blend b u v ≤ _
  unfold blend
  linarith only [eq,
    mul_le_mul_of_nonneg_left h0 (show 0 ≤ u^8 by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ u^7*v by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ u^6*v^2 by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ u^5*v^3 by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ u^4*v^4 by positivity),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ u^3*v^5 by positivity),
    mul_le_mul_of_nonneg_left h6 (show 0 ≤ u^2*v^6 by positivity),
    mul_le_mul_of_nonneg_left h7 (show 0 ≤ u*v^7 by positivity),
    mul_le_mul_of_nonneg_left h8 (show 0 ≤ v^8 by positivity)]

def interval (c : Power) (l r L R : ℤ) : Bool := test (shift c l (r-l)) L R

theorem interval_sound (c : Power) (l r L R : ℤ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (h : interval c l r L R = true) :
    280 * eval c (u*l + v*r) ≤ u*L + v*R := by
  have a := test_sound _ _ _ _ _ hu hv e h
  rw [shift_eval,Int.cast_sub,show (l:ℝ) + (r-l)*v = u*l + v*r by
    linear_combination -(l:ℝ)*e] at a
  exact a

end Degree8

/-- Multipliers of 1, t, k, tk, k², tk², t²k², tk³, k⁴ respectively. -/
structure Moments where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ

noncomputable def value (p : Moments) (t k : ℝ) : ℝ :=
  p.a + p.b*t + p.c*k + p.d*(t*k) + p.e*k^2 + p.f*(t*k^2) + p.g*(t^2*k^2) +
    p.h*(t*k^3) + p.i*k^4

/-- Clear all denominators for x = 32t, 4k = s-t². -/
def power (s : ℤ) (p : Moments) : Degree8.Power :=
  ⟨32^8*(256*p.a+64*s*p.c+16*s^2*p.e+s^4*p.i),
   32^7*(256*p.b+64*s*p.d+16*s^2*p.f+4*s^3*p.h),
   32^6*(-64*p.c-32*s*p.e+16*s^2*p.g-4*s^3*p.i),
   32^5*(-64*p.d-32*s*p.f-12*s^2*p.h),
   32^4*(16*p.e-32*s*p.g+6*s^2*p.i),
   32^3*(16*p.f+12*s*p.h), 32^2*(16*p.g-4*s*p.i), -128*p.h, p.i⟩

def den : ℤ := 280*256*32^8

theorem power_eval (s : ℤ) (p : Moments) (t k : ℝ) (e : 4*k = s-t^2) :
    280 * Degree8.eval (power s p) (32*t) = den * value p t k := by
  rw [show k = (s-t^2)/4 by linarith]
  simp only [Degree8.eval,power,den,value]
  push_cast
  ring

def power6 (s : ℤ) (p : Moments) : Degree6.Power :=
  ⟨4^6*(16*p.a+4*s*p.c+s^2*p.e), 4^5*(16*p.b+4*s*p.d+s^2*p.f),
   4^4*(-4*p.c-2*s*p.e+s^2*p.g), 4^3*(-4*p.d-2*s*p.f),
   4^2*(p.e-2*s*p.g), 4*p.f, p.g⟩

def den6 : ℤ := 60*16*4^6

theorem power6_eval (s : ℤ) (p : Moments) (t k : ℝ) (e : 4*k = s-t^2)
    (a : p.h = 0) (b : p.i = 0) :
    60 * Degree6.eval (power6 s p) (4*t) = den6 * value p t k := by
  rw [show k = (s-t^2)/4 by linarith]
  simp only [Degree6.eval,power6,den6,value,a,b]
  push_cast
  ring

end LeapsInBounds.Proofs.BookRamsey915.Bernstein
