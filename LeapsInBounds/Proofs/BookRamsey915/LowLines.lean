module
public import LeapsInBounds.Proofs.BookRamsey915.TriLines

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

def axes (f : Axis → Ledger) := f 0+f 1+f 2

def normalLow (j : Axis) (f : Star → ℤ) (g : ℤ → ℤ) : Ledger where
  normal := f
  low k r := if k = j then g r else 0

def massLine (s : Shape) (j : Axis) :=
  normalLow j (fun p => p.e j) fun _ => s.B j-2*s.H j

def redLine (s : Shape) (j : Axis) :=
  normalLow j (fun p => p.e j*bit p.mask j) fun r => inside s j j-r

def seenLine (s : Shape) (j k : Axis) :=
  normalLow j (fun p => p.e j*bit p.mask k) fun _ => inside s j k-s.H j

def shortU (s : Shape) (j k : Axis) := 1+3*(2*s.A j k-1)+3*s.E j k
def hhLine (s : Shape) :=
  ({ hh := fun j k u => u-shortU s j k } : Ledger) +
    Ledger.scale (-2) (seenLine s 0 1+seenLine s 0 2+seenLine s 1 2)

def seenPair (s : Shape) (j k : Axis) := seenLine s j k+Ledger.scale (-1) (seenLine s k j)

def symmetryLines (s : Shape) (w : Axis → Axis → ℤ) :=
  axes fun j => axes fun k => Ledger.scale (w j k) (seenPair s j k)

def balance (s : Shape) (m r : Axis → ℤ) :=
  axes fun j => Ledger.scale (m j) (massLine s j)+Ledger.scale (r j) (redLine s j)

lemma axesZero {s : Shape} (L : Label G s) (f : Axis → Ledger)
    (p : ∀ j, Ledger.eval L (f j) = 0) : Ledger.eval L (axes f) = 0 := by
  simp only [axes,Ledger.add,p,add_zero]

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma nl (j : Axis) (f : Star → ℤ) (g : ℤ → ℤ) :
    Ledger.eval L (normalLow j f g) = (∑ i ∈ normals G, f (L.star i))+g (G.red (L.atLow j)) := by
  simp [Ledger.eval,normalLow,sides]

lemma massEval (j : Axis) : Ledger.eval L (massLine s j) = 0 := by
  rw [massLine,L.nl]
  have e := L.external (L.atLow j)
  rw [L.lowWeight,L.lowB] at e
  simp only [star,G.E_symm _ (L.atLow j)]
  omega

lemma seenEval (j k : Axis) : Ledger.eval L (seenLine s j k) = L.viewed j k-s.H j := by
  rw [seenLine,L.nl,L.seenSplit]
  simp only [star]; ring

lemma redEval (j : Axis) : Ledger.eval L (redLine s j) = 0 := by
  rw [redLine,L.nl]
  have m := L.seenSplit j j
  change G.red (L.atLow j) = _ at m
  rw [m]; simp only [star]; ring

lemma hhEval : Ledger.eval L (hhLine s) = 0 := by
  rw [hhLine,Ledger.add,Ledger.smul,Ledger.add,Ledger.add,L.seenEval,L.seenEval,L.seenEval]
  simp only [Ledger.eval,sides,sum_const_zero,zero_add]
  rw [L.pairU _ _ (by decide),L.pairU _ _ (by decide),L.pairU _ _ (by decide)]
  unfold shortU
  ring

lemma symEval (w : Axis → Axis → ℤ) : Ledger.eval L (symmetryLines s w) = 0 := by
  refine axesZero G L _ fun j => axesZero G L _ fun k => ?_
  rw [Ledger.smul,seenPair,Ledger.add,Ledger.smul,L.seenEval,L.seenEval,
    viewed,viewed,L.symmetry j k]
  ring

lemma balanceEval (m r : Axis → ℤ) : Ledger.eval L (balance s m r) = 0 := by
  refine axesZero G L _ fun j => ?_
  rw [Ledger.add,Ledger.smul,Ledger.smul,L.redEval,L.massEval]; ring

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
