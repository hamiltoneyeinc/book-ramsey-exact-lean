module
public import LeapsInBounds.Proofs.BookRamsey915.GraphDual

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

structure Caps where
  normal : ℤ → ℤ
  low : Axis → ℤ
  nn : ℤ → ℤ → ℤ
  lh : ℤ → Axis → ℤ → ℤ → ℤ
  hh : Axis → Axis → ℤ

namespace Caps
variable (c : Caps)

def pair (r t : ℤ) := if r ≤ t then c.nn r t else c.nn t r

def stars (p : Star) :=
  threeSum fun j => c.lh p.r j (bit p.mask j) (p.e j)

def symmetric (f : Ledger) (w r t A e u : ℤ) :=
  f.nn r t A e u+f.nn t r A e u+w*singleBlue.nn r t A e u

def testStar (s : Shape) (d : ℤ) (f : Ledger) (m : ℤ) :=
  let r := wt m
  through r fun a => through (r-a) fun b => through (r-a-b) fun g =>
  let es : Axis → ℤ := ![a,b,g]
  let X := bit m 0*a+bit m 1*b+bit m 2*g
  let full := (0 < a ∧ s.B 0 = s.H 0-1) ∨ (0 < b ∧ s.B 1 = s.H 1-1) ∨
    (0 < g ∧ s.B 2 = s.H 2-1)
  through s.c fun n0 =>
    !decide (full → n0 = s.c) ||
  through s.N7 fun n3 =>
    !decide ((Star.mk m es 0 n0 n3).capacity s ∧ (d = 2 → r = 1 → 0 < n3)) ||
  through r fun k =>
    !decide (X ≤ 2*k ∧ 2*k ≤ 2*r-(a+b+g)+X ∧ (0 ≤ d → r = 3 → 2*k ≤ d)) ||
      let p : Star := ⟨m,es,2*k,n0,n3⟩
      decide (f.normal p + c.stars p ≤ c.normal m)

def starsOK (s : Shape) (d : ℤ) (f : Ledger) :=
  through 7 fun m => !decide (0 < s.pop m) || c.testStar s d f m

def allLow (p : Axis → Bool) := p 0 && p 1 && p 2

def lowsOK (s : Shape) (f : Ledger) :=
  allLow fun j => through (s.H j) fun k =>
    let X := inside s j j
    !decide (X ≤ 2*k ∧ 2*k ≤ 2*s.H j-s.B j+X) || decide (f.low j (2*k) ≤ c.low j)

def along (i j : Kind) (A e : ℤ) (p : ℤ → Bool) :=
  through (2*i.r-e) fun v =>
    let u := base i j A e+2*v
    !decide (line j i A e u) || p u

def narrow (s : Shape) (d r t A e u : ℤ) : Prop :=
  (r = 3 → t = 3 → 2 ≤ s.N7) ∧
  (0 ≤ d → r = 3 → t = 3 → e = d ∧ u ≤ 7*d-6) ∧
  (0 ≤ d → r = 2 → t = 3 → A = 0 ∧ u ≤ 3*e+6-2*d)

instance (s : Shape) (d r t A e u : ℤ) : Decidable (narrow s d r t A e u) := by
  unfold narrow; infer_instance

def normalsOK (s : Shape) (d : ℤ) (f : Ledger) (w : ℤ) :=
  through 3 fun r => through 3 fun t => !decide (r ≤ t) ||
  through 1 fun A => through r fun e =>
    along ⟨0,r⟩ ⟨0,t⟩ A e fun u => !decide (narrow s d r t A e u) ||
      decide (symmetric f w r t A e u ≤ c.nn r t)

def lowerU (s : Shape) (r : ℤ) (j : Axis) (A e : ℤ) :=
  1+3*(2*A-1)+5*e-2*s.H j+2*(r-A)

def crossOK (s : Shape) (f : Ledger) :=
  through 3 fun r => allLow fun j => through 1 fun A =>
  !decide (r = 0 → A = 0) || through r fun e =>
    along ⟨0,r⟩ ⟨1,s.H j⟩ A e fun u =>
      !decide (s.b = 3 → lowerU s r j A e ≤ u) ||
      decide (f.lh r j A e u ≤ c.lh r j A e)

def edgeOK (s : Shape) (f : Ledger) (j k : Axis) :=
  along ⟨1,s.H j⟩ ⟨1,s.H k⟩ (s.A j k) (s.E j k) fun u =>
    !decide (s.b = 3 → 3 ≤ u) || decide (f.hh j k u ≤ c.hh j k)

def edgesOK (s : Shape) (f : Ledger) :=
  c.edgeOK s f 0 1 && c.edgeOK s f 0 2 && c.edgeOK s f 1 2

structure Checked (s : Shape) (d : ℤ) (w : Dual) : Prop where
  normal : c.normalsOK s d (w.lines s d) w.mm1 = true
  cross : c.crossOK s (w.lines s d) = true
  edges : c.edgesOK s (w.lines s d) = true
  lows : c.lowsOK s (w.lines s d) = true
  stars : c.starsOK s d (w.lines s d) = true

lemma lowOK {p : Axis → Bool} (h : allLow p = true) (j : Axis) : p j = true := by
  simp only [allLow,Bool.and_eq_true] at h
  fin_cases j <;> tauto

lemma alongOK {i j : Kind} {A e u : ℤ} {p : ℤ → Bool}
    (h : along i j A e p = true) (l : line i j A e u) (r : line j i A e u) : p u = true := by
  unfold line at l
  have v := through_ok h ((u-base i j A e)/2) (by omega) (by omega)
  simpa only [show base i j A e+2*((u-base i j A e)/2)=u by omega,r,decide_true,
    Bool.not_true,Bool.false_or] using v

end Caps
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
