module
public import LeapsInBounds.Proofs.BookRamsey915.Columns

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915
open Columns Bernstein Grid

deriving instance DecidableEq for Bernstein.Moments

def scaleMoments (m : ℤ) (p : Moments) : Moments :=
  ⟨m*p.a,m*p.b,m*p.c,m*p.d,m*p.e,m*p.f,m*p.g,m*p.h,m*p.i⟩

namespace Seven

structure Form where
  raw : Weights
  maxima : Ceilings
  polys : List Moments
  mult : ℤ
  node : ℤ
  neg : List ℤ
  pos : List ℤ

def Form.graph (f : Form) : Weights :=
  { f.raw with
    localPoly := fun i => scaleMoments (49*den6) (f.raw.localPoly i)
    border := scaleMoments den6 f.raw.border }

def left (b : ℤ) : ℤ := if b = 0 then 20 else if b ≤ 2 then 16 else 12

def spectral (b : ℤ) (f : Form) : Bool :=
  chain6 65 (f.node+den6*f.mult) (-(left b)) f.polys (-41) f.neg &&
  chain6 65 (f.node-den6*f.mult) 41 f.polys (left b) f.pos

def eligible (b : ℤ) (f : Form) : Bool :=
  decide (f.raw.rmax = 0 ∧ f.raw.t2 = 0 ∧ f.raw.border ∈ f.polys) &&
  each 7 b (fun i => decide (f.raw.localPoly i ∈ f.polys ∧
    (f.raw.localPoly i).h = 0 ∧ (f.raw.localPoly i).i = 0))

structure Checked (b : ℤ) (f : Form) : Prop where
  weights : eligible b f = true
  intervals : spectral b f = true
  graph : verify f.graph 7 b f.maxima = true

def offset (f : Form) (sig : ℤ) := 98*(50*f.node - den6*f.mult*sig)

def universal (b sig : ℤ) (f : Form) (v e : ℤ) : Bool :=
  (each 7 b fun i => decide (f.maxima.vtx i ≤ v) && each 7 b fun j =>
    decide (before i j → f.maxima.pair i j ≤ e)) &&
  decide (98*v+2352*e+offset f sig < 0)

lemma pointwise {b : ℤ} {f : Form} (a : Checked b f) {p : Moments} (hp : p ∈ f.polys)
    {t k : ℝ} (eq : 4*k = 65-t^2) (lo : left b ≤ 4*|t|) (hi : 4*|t| ≤ 41) :
    (den6:ℝ)*(value p t k + f.mult*(if 0 ≤ t then (1:ℝ) else -1)) ≤ f.node := by
  have v := a.intervals
  rw [spectral,Bool.and_eq_true] at v
  have e : 4*k = ((65:ℤ):ℝ)-t^2 := by norm_num; exact eq
  split
  next h =>
    rw [abs_of_nonneg h] at lo hi
    have r := covered6 v.2 hp e lo (by norm_num; exact hi)
    push_cast at r
    linarith only [r]
  next h =>
    rw [abs_of_neg (lt_of_not_ge h)] at lo hi
    have r := covered6 v.1 hp e (by push_cast; linarith) (by push_cast; linarith)
    push_cast at r
    linarith only [r]

end Seven
end LeapsInBounds.Proofs.BookRamsey915
