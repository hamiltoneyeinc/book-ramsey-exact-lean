module
public import LeapsInBounds.Proofs.BookRamsey915.LowSeen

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

/-- A directed normal pair supplies one summand per direction. All other
pairs occur once, with low endpoints identified by their axis. -/
structure Ledger where
  normal : Star → ℤ := fun _ => 0
  low : Axis → ℤ → ℤ := fun _ _ => 0
  nn : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ := fun _ _ _ _ _ => 0
  lh : ℤ → Axis → ℤ → ℤ → ℤ → ℤ := fun _ _ _ _ _ => 0
  hh : Axis → Axis → ℤ → ℤ := fun _ _ _ => 0

def U (i j : V) := H G (some i) (some j)
lemma Usymm (i j : V) : U G i j = U G j i := Five.symDB G _ _

def radius (i : V) := (kind G i).r

namespace Ledger
variable {G} {s : Shape} (L : Label G s)

instance : Add Ledger := ⟨fun f g =>
  ⟨f.normal+g.normal,f.low+g.low,f.nn+g.nn,f.lh+g.lh,f.hh+g.hh⟩⟩

def scale (z : ℤ) (f : Ledger) : Ledger :=
  ⟨fun p => z*f.normal p, fun j r => z*f.low j r,
    fun i j a e u => z*f.nn i j a e u,fun i j a e u => z*f.lh i j a e u,
    fun i j u => z*f.hh i j u⟩

def eval (f : Ledger) :=
  (∑ i ∈ normals G, f.normal (L.star i)) +
  (∑ j, f.low j (G.red (L.atLow j))) +
  (∑ i ∈ normals G, ∑ j ∈ (normals G).erase i,
    f.nn (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j)) +
  (∑ i ∈ normals G, ∑ j, f.lh (radius G i) j (G.A i (L.atLow j)) (G.E i (L.atLow j))
    (U G i (L.atLow j))) +
  sides fun j k => f.hh j k (L.mixed j k)

lemma add (f g : Ledger) : eval L (f+g) = eval L f+eval L g := by
  change eval L ⟨f.normal+g.normal,f.low+g.low,f.nn+g.nn,f.lh+g.lh,f.hh+g.hh⟩ = _
  simp only [eval,Pi.add_apply,sum_add_distrib,sides]
  ring

lemma smul (z : ℤ) (f : Ledger) : eval L (scale z f) = z*eval L f := by
  simp only [eval,scale,← mul_sum,sides]
  ring

end Ledger

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma sumOff (f : V → V → ℤ) :
    (∑ i, ∑ j ∈ J i, f i j) =
    (∑ i ∈ normals G, ∑ j ∈ (normals G).erase i, f i j) +
    (∑ i ∈ normals G, ∑ k, (f i (L.atLow k)+f (L.atLow k) i)) +
    sides (fun j k => f (L.atLow j) (L.atLow k)+f (L.atLow k) (L.atLow j)) := by
  have n (i) (hi : i ∈ normals G) :
      ∑ j ∈ J i, f i j = (∑ j ∈ (normals G).erase i, f i j)+(∑ k, f i (L.atLow k)) := by
    rw [sum_erase_eq_sub (mem_univ i),L.splitSum,sum_erase_eq_sub hi]; ring
  have k (i : Axis) :
      ∑ j ∈ J (L.atLow i), f (L.atLow i) j =
      (∑ j ∈ normals G, f (L.atLow i) j)+(∑ j, f (L.atLow i) (L.atLow j))-
        f (L.atLow i) (L.atLow i) := by
    rw [sum_erase_eq_sub (mem_univ _),L.splitSum]
  rw [L.splitSum,sum_congr rfl n]
  simp only [k,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f := fun i j => f (L.atLow i) j)]
  simp only [sum3,sides]; ring

end Label

def baseLedger (s : Shape) (w : Weights) : Ledger where
  normal p := vertex w 3 0 ⟨0,p.r⟩ p.B p.R
  low j r := vertex w 3 0 ⟨1,s.H j⟩ (s.B j) r
  nn i j := directed w ⟨0,i⟩ ⟨0,j⟩
  lh i j := edge w ⟨0,i⟩ ⟨1,s.H j⟩
  hh j k := edge w ⟨1,s.H j⟩ ⟨1,s.H k⟩ (s.A j k) (s.E j k)

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma normalRad (i : V) (x : i ∈ normals G) : radius G i = (L.star i).r := by
  rw [radius,L.normalKind i (normal G x)]; rfl

lemma tagRad (i : V) (x : i ∈ normals G) : kind G i = ⟨0,radius G i⟩ := by
  simp only [kind,radius,normal G x]

lemma ledger (w : Weights) : Ledger.eval L (baseLedger s w) = ∑ i, bill G w i := by
  let f (i j) := directed w (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j)
  have e : (∑ i, bill G w i) =
      (∑ i, vertex w 3 0 (kind G i) (G.loss i) (G.red i)) + (∑ i, ∑ j ∈ J i, f i j) := by
    simp only [bill,L.roster.loss,noDouble G L.roster.loss,f,U,sum_add_distrib]
    rfl
  rw [e,L.splitSum,L.sumOff]
  have z (i j : V) :
      f i j+f j i = edge w (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j) := by
    unfold f; rw [G.symm j i,G.E_symm j i,Usymm G j i]; rfl
  unfold Ledger.eval
  simp only [baseLedger,z,L.lowKind,L.lowB,L.lowAdj,L.lowEdge]
  rw [← add_assoc,← add_assoc]
  congr 1
  congr 1
  · congr 1
    · congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [L.starB,L.normalKind i (normal G hi)]; rfl
    · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
        unfold f; rw [tagRad i hi,tagRad j (mem_erase.mp hj).2]
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by rw [tagRad i hi]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
