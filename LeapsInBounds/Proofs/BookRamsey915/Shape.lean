module
public import LeapsInBounds.Proofs.BookRamsey915.Roster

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

abbrev Axis := Fin 3

def bit (m : ℤ) (s : Axis) := m / (2^s.val) % 2

def wt (m : ℤ) := bit m 0+bit m 1+bit m 2

def dot (m n : ℤ) := bit m 0*bit n 0+bit m 1*bit n 1+bit m 2*bit n 2

structure Shape where
  a : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace Shape
variable (s : Shape)

def b := s.x+s.y+s.z
def H (j : Axis) := if j = 2 then 3 else s.a
def A (j k : Axis) := if j = k then 0 else if j = 2 ∨ k = 2 then 1 else s.a-2
def E (j k : Axis) := if j = k then 0 else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then s.x else
  if j = 0 ∨ k = 0 then s.y else s.z
def B (j : Axis) := s.E j 0 + s.E j 1 + s.E j 2
def N7 := 16-3*s.a-s.b-s.c
def N3 := 10-3*(s.a-2)-s.x-s.N7
def N5 := 8-s.y-(s.a-2)-s.N7
def N6 := 8-s.z-(s.a-2)-s.N7
def N1 := 23-s.a-s.N3-s.N5-s.N7
def N2 := 23-s.a-s.N3-s.N6-s.N7
def N4 := 20-s.N5-s.N6-s.N7
def pop (m : ℤ) := if m = 0 then s.c else if m = 1 then s.N1 else if m = 2 then s.N2 else
  if m = 3 then s.N3 else if m = 4 then s.N4 else if m = 5 then s.N5 else
  if m = 6 then s.N6 else s.N7

def valid : Prop :=
  exceptional s.a s.b s.c ∧ 0 ≤ s.x ∧ 0 ≤ s.y ∧ 0 ≤ s.z ∧ s.z ≤ s.y ∧
  (s.a = 3 → s.y ≤ s.x) ∧ s.x+s.y ≤ s.a-1 ∧ s.x+s.z ≤ s.a-1 ∧ s.y+s.z ≤ 2

instance : Decidable s.valid := by unfold valid; infer_instance

end Shape

structure Label (s : Shape) where
  i : V
  j : V
  k : V
  roster : Roster G i j k
  sorted : Roster.ordered G s.a i j k
  xy : G.E i j = s.x
  xz : G.E i k = s.y
  yz : G.E j k = s.z
  census : Three.Census G s.a s.b s.c
  active : exceptional s.a s.b s.c

theorem label {a b c : ℤ} (t : G.T 23 = -3) (q : Three.Census G a b c)
    (e : exceptional a b c) : ∃ s, Nonempty (Label G s) := by
  obtain ⟨i,j,k,h,r⟩ := roster G t q
  exact ⟨⟨a,c,G.E i j,G.E i k,G.E j k⟩,⟨i,j,k,h,r,rfl,rfl,rfl,
    by change Three.Census G a (G.E i j+G.E i k+G.E j k) c; rw [(h.edges q).2]; exact q,
    by change exceptional a (G.E i j+G.E i k+G.E j k) c; rw [(h.edges q).2]; exact e⟩⟩

namespace Label
variable {G} {s : Shape} (L : Label G s)

def atLow : Axis → V := ![L.i,L.j,L.k]
def mask (v : V) := G.A v L.i+2*G.A v L.j+4*G.A v L.k

lemma sum3 (f : Axis → ℤ) : ∑ j, f j = f 0+f 1+f 2 := by rw [Fin.sum_univ_three]

lemma sum (f : V → ℤ) : ∑ v, G.low v*f v = ∑ j, f (L.atLow j) := by
  rw [L.roster.sum,sum3]; rfl

lemma low (j : Axis) : G.low (L.atLow j) = 1 := by
  fin_cases j
  · exact L.roster.bits.1
  · exact L.roster.bits.2.1
  · exact L.roster.bits.2.2

lemma lowAdj (j k : Axis) : G.A (L.atLow j) (L.atLow k) = s.A j k := by
  obtain ⟨h,u,v,_⟩ := L.sorted
  fin_cases j <;> fin_cases k <;>
    simp [atLow,Shape.A,G.loopless,G.symm L.j L.i,G.symm L.k L.i,G.symm L.k L.j,h,u,v]

lemma lowEdge (j k : Axis) : G.E (L.atLow j) (L.atLow k) = s.E j k := by
  fin_cases j <;> fin_cases k <;>
    norm_num [atLow,Shape.E,Five.zeroE,G.E_symm L.j L.i,G.E_symm L.k L.i,
      G.E_symm L.k L.j,L.xy,L.xz,L.yz]

lemma lowQ (j : Axis) : G.q (L.atLow j) = s.H j-1 := by
  have v : G.q (L.atLow j) = s.A j 0 + s.A j 1 + s.A j 2 := by
    rw [← L.lowAdj,← L.lowAdj,← L.lowAdj,L.roster.q]; rfl
  rw [v]
  fin_cases j <;> norm_num [Shape.A,Shape.H] <;> ring

lemma lowB (j : Axis) : G.loss (L.atLow j) = s.B j := by
  rw [Shape.B,← L.lowEdge,← L.lowEdge,← L.lowEdge,L.roster.mass]; rfl

lemma lowKind (j : Axis) : kind G (L.atLow j) = ⟨1,s.H j⟩ := by
  rw [kind,L.roster.triple.wt,L.low,L.lowQ]; simp; omega

lemma mask_range (v : V) : 0 ≤ L.mask v ∧ L.mask v ≤ 7 := by
  have := G.zero_one v L.i
  have := G.zero_one v L.j
  have := G.zero_one v L.k
  unfold mask; omega

lemma mark (v : V) (j : Axis) : bit (L.mask v) j = G.A v (L.atLow j) := by
  have := G.zero_one v L.i
  have := G.zero_one v L.j
  have := G.zero_one v L.k
  fin_cases j <;> norm_num [bit,mask,atLow] <;> omega

lemma normalKind (v : V) (n : G.low v = 0) : kind G v = ⟨0,wt (L.mask v)⟩ := by
  rw [wt,L.mark,L.mark,L.mark,kind,L.roster.triple.wt,n,L.roster.q]
  change Columns.Kind.mk 0 _ = ⟨0,G.A v L.i+G.A v L.j+G.A v L.k⟩
  simp

include L in
theorem valid : s.valid := by
  have d (j : Axis) : s.B j ≤ s.H j-1 := by
    rw [← L.lowB,← L.lowQ]
    exact L.roster.triple.internal _ (L.low j)
  have f := d 0
  have g := d 1
  have h := d 2
  norm_num [Shape.B,Shape.E,Shape.H] at f g h
  have n := G.E_nonneg L.i L.j
  have m := G.E_nonneg L.i L.k
  have l := G.E_nonneg L.j L.k
  have a := L.xy
  have b := L.xz
  have c := L.yz
  have z := L.sorted
  unfold Roster.ordered at z
  exact ⟨L.active,by omega⟩

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
