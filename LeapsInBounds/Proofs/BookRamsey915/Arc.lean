module
public import LeapsInBounds.Proofs.BookRamsey915.Ledger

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

abbrev Arc := Kind → Kind → ℤ → ℤ → ℤ → ℤ

def both (f : Arc) (i j : Kind) (a e u : ℤ) := f i j a e u+f j i a e u

def arrows (s : Shape) (f : Arc) : Ledger where
  nn i j := f ⟨0,i⟩ ⟨0,j⟩
  lh i j := both f ⟨0,i⟩ ⟨1,s.H j⟩
  hh j k := both f ⟨1,s.H j⟩ ⟨1,s.H k⟩ (s.A j k) (s.E j k)

def points (s : Shape) (f : Kind → ℤ → ℤ → ℤ) : Ledger where
  normal p := f ⟨0,p.r⟩ p.B p.R
  low j r := f ⟨1,s.H j⟩ (s.B j) r

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma pts (f : Kind → ℤ → ℤ → ℤ) :
    Ledger.eval L (points s f) = ∑ i, f (kind G i) (G.loss i) (G.red i) := by
  rw [L.splitSum]
  simp only [Ledger.eval,points,sides,sum_const_zero,add_zero,L.lowKind,L.lowB]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  rw [L.starB,L.normalKind i (normal G hi)]; rfl

lemma arcs (f : Arc) : Ledger.eval L (arrows s f) =
    ∑ i, ∑ j ∈ J i, f (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j) := by
  have z (i j : V) :
      f (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j) +
      f (kind G j) (kind G i) (G.A j i) (G.E j i) (U G j i) =
      both f (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j) := by
    rw [G.symm j i,G.E_symm j i,Usymm G j i]; rfl
  rw [L.sumOff]
  simp only [z]
  simp only [Ledger.eval,arrows,L.lowKind,L.lowAdj,L.lowEdge,sum_const_zero,
    zero_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [tagRad i hi,tagRad j (mem_erase.mp hj).2]
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by rw [tagRad i hi]

end Label

def triPart (s : Shape) (p : Kind → ℤ) :=
  points s (fun i b r => -p i*(i.v^2+i.f r^2-65*i.m+4*i.cube b)) +
  arrows s (fun i j _ e u => -p i*(u^2-65*e^2+4*e^2*(2*i.d+j.d)))

lemma triEval {s : Shape} (L : Label G s) (p : Kind → ℤ) :
    Ledger.eval L (triPart s p) = 4*∑ i, p (kind G i)*triangle G i := by
  rw [triPart,Ledger.add,L.pts,L.arcs,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Kind.m,Kind.cube,vf,vv,vx,vd,← mul_sum,U]
  have z := residualRow G i
  rw [← mul_add,z]; ring

def fourthPart (s : Shape) (r : Rate) :=
  arrows s fun i j _ e _ =>
    if i = unitId then (r.unit4:ℤ)*(2*e*upper2 j)-r.low4*(e*(1+2*j.r+10*j.x)) else 0

lemma fourthEval {s : Shape} (L : Label G s) (r : Rate) :
    -(∑ i, Rate.correction G r i) ≤ Ledger.eval L (fourthPart s r) := by
  rw [fourthPart,L.arcs,Fintype.sum_option]
  simp only [Rate.correction,zero_add,← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : kind G i = unitId
  · have x := fourthBounds G L.roster.loss i h
    simp only [h,ite_true,sum_erase_eq_sub (mem_univ i),vx,Five.zeroE,
      mul_zero,zero_mul,sub_zero,sum_sub_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left x.1 (Int.natCast_nonneg r.low4),
      mul_le_mul_of_nonneg_left x.2 (Int.natCast_nonneg r.unit4)]
  simp [h]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
