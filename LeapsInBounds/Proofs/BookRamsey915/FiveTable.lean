module
public import LeapsInBounds.Proofs.BookRamsey915.FivePolynomial

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
structure Dual where
  p : Poly
  h : ℤ
  c : ℤ
  l : ℤ
  m : ℤ
  pay : ℤ → ℤ → ℤ

def lo : Dual := ⟨lower, -3780295, -10574845, -32527511, 9162596, fun x w =>
  if x = 0 then
    if w = 2 then -3683816 else if w = 4 then -8601694 else if w = 6 then -15281380 else -18437450
  else
    if w = 2 then -25049221 else if w = 4 then -21835222 else if w = 6 then -25804282 else -31569106⟩

def hi : Dual := ⟨upperPoly, -10114365, -21582989, 47443445, -57814758, fun x w =>
  if x = 0 then
    if w = 2 then -88833382 else if w = 4 then -103667366 else if w = 6 then -122097847 else -141427453
  else
    if w = 2 then -86547725 else if w = 4 then -113242569 else if w = 6 then -135626671 else -156933087⟩

def total (d : Dual) := d.p.a*50 + d.p.b*184 + d.p.c*18 - d.p.d*98 +
  d.p.e*64 + d.p.f*112 + d.p.g*252 + d.h*616 + d.c*49 + d.l*5 + d.m*132

def charge (d : Dual) (x w y e r u : ℤ) :=
  d.p.d*(2*r) + d.p.e*e + d.p.f*(u+6*x*r) +
    d.p.g*(3*x*y+9*x*e+e*(w-e)) - d.h*(4*x*y) - d.pay x w

def start (x w y e r : ℤ) := x + 3*x*(2*r-1) + (5-2*y)*e - w
def stop (x w y e r : ℤ) := start x w y e r + 2*(w-e)

def rowTest (d : Dual) (x w : ℤ) : Prop :=
  d.h*(w^2 + 2*x*w) + d.c + d.l*x + d.m*w ≤ w*d.pay x w - d.p.f*(x*w)

instance (d : Dual) (x w : ℤ) : Decidable (rowTest d x w) := by
  unfold rowTest; infer_instance

def upto (test : ℤ → Bool) : ℕ → Bool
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

def entry (d : Dual) (x w y v e r : ℤ) : Bool :=
  let a := max (start x w y e r) (start y v x e r)
  let b := min (stop x w y e r) (stop y v x e r)
  decide (a ≤ b → 0 ≤ charge d x w y e r a + charge d y v x e r a ∧
                  0 ≤ charge d x w y e r b + charge d y v x e r b)

def test (d : Dual) : Bool :=
  decide (d.p.g ≤ 0) && upto (fun x => upto (fun i =>
    let w := 2*i
    decide ((w = 0 → x = 0) → rowTest d x w) &&
    upto (fun y => upto (fun j =>
      let v := 2*j
      upto (fun k =>
        let e := k+1
        decide (w < e ∨ v < e ∨ w+4*x < 2*e ∨ v+4*y < 2*e) ||
        (entry d x w y v e 0 && entry d x w y v e 1)) 6) 5) 2) 5) 2

theorem lo_ok : test lo = true := by decide +kernel
theorem hi_ok : test hi = true := by decide +kernel

theorem row_ok {d : Dual} (h : test d = true) (x w : ℤ) (hx : 0 ≤ x ∧ x < 2)
    (hw : 0 ≤ w ∧ w ≤ 8 ∧ w % 2 = 0 ∧ (w = 0 → x = 0)) :
    d.p.g ≤ 0 ∧ rowTest d x w := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := checked (checked h.2 x hx.1 hx.2) (w/2) (by omega) (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq,show 2*(w/2)=w by omega] at a
  exact ⟨h.1,a.1 hw.2.2.2⟩

theorem edge_ok {d : Dual} (h : test d = true) (x w y v e r u : ℤ)
    (hx : 0 ≤ x ∧ x < 2) (hy : 0 ≤ y ∧ y < 2)
    (hw : 0 ≤ w ∧ w ≤ 8 ∧ w % 2 = 0) (hv : 0 ≤ v ∧ v ≤ 8 ∧ v % 2 = 0)
    (he : 0 < e ∧ e ≤ w ∧ e ≤ v ∧ 2*e ≤ w+4*x ∧ 2*e ≤ v+4*y)
    (hr : r = 0 ∨ r = 1)
    (hu : start x w y e r ≤ u ∧ start y v x e r ≤ u ∧
          u ≤ stop x w y e r ∧ u ≤ stop y v x e r) :
    0 ≤ charge d x w y e r u + charge d y v x e r u := by
  rw [test,Bool.and_eq_true] at h
  have a := checked (checked h.2 x hx.1 hx.2) (w/2) (by omega) (by omega)
  rw [Bool.and_eq_true] at a
  have b := checked (checked a.2 y hy.1 hy.2) (v/2) (by omega) (by omega)
  have f := checked b (e-1) (by omega) (by omega)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    show 2*(w/2)=w by omega,show 2*(v/2)=v by omega,sub_add_cancel] at f
  have m : entry d x w y v e r = true := by
    rcases hr with a|a <;> rw [a]
    · exact (f.resolve_left (by omega)).1
    exact (f.resolve_left (by omega)).2
  simp only [entry,decide_eq_true_eq] at m
  have l := max_le hu.1 hu.2.1
  have s := le_min hu.2.2.1 hu.2.2.2
  obtain ⟨l₁,s₁⟩ := m (l.trans s)
  unfold charge at l₁ s₁ ⊢
  rcases le_total 0 d.p.f with pos|neg
  · linarith only [l₁,mul_le_mul_of_nonneg_left l pos]
  linarith only [s₁,mul_le_mul_of_nonpos_left s neg]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
