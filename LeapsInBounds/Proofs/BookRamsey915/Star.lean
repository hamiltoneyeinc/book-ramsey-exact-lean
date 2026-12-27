module
public import LeapsInBounds.Proofs.BookRamsey915.StarCounts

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

structure Star where
  mask : ℤ
  e : Axis → ℤ
  R : ℤ
  n0 : ℤ
  n3 : ℤ

namespace Star
variable (p : Star)

def r := wt p.mask
def B := p.e 0+p.e 1+p.e 2
def X := bit p.mask 0*p.e 0+bit p.mask 1*p.e 1+bit p.mask 2*p.e 2
def need (s : Shape) (j : Axis) :=
  12-4*bit p.mask j-p.e j-Label.internalSeen s p.mask j
def n2 (s : Shape) := p.need s 0+p.need s 1+p.need s 2-(23-p.r)+p.n0-2*p.n3
def n1 (s : Shape) := 23-p.r-p.n0-p.n2 s-p.n3
def n (s : Shape) (t : ℤ) := if t = 0 then p.n0 else if t = 1 then p.n1 s else
  if t = 2 then p.n2 s else p.n3

def room (s : Shape) (m : ℤ) := s.pop m-(if p.mask = m then 1 else 0)

def capacity (s : Shape) : Prop :=
  0 ≤ p.n0 ∧ p.n0 ≤ p.room s 0 ∧ 0 ≤ p.n3 ∧ p.n3 ≤ p.room s 7 ∧
  0 ≤ p.n1 s ∧ 0 ≤ p.n2 s ∧ p.n2 s ≤ p.room s 3+p.room s 5+p.room s 6

instance (s : Shape) : Decidable (p.capacity s) := by unfold capacity; infer_instance

end Star

namespace Label
variable {G} {s : Shape} (L : Label G s)

def star (v : V) : Star :=
  ⟨L.mask v,fun j => G.E v (L.atLow j),G.red v,neighbors G v 0,neighbors G v 3⟩

lemma starB (v : V) : (L.star v).B = G.loss v := (L.roster.mass v).symm

lemma starX (v : V) :
    (L.star v).X = ∑ j, G.A v (L.atLow j)*G.E v (L.atLow j) := by
  rw [sum3,Star.X,star]
  simp only [L.mark]

lemma starN (v : V) (hv : v ∈ normals G) :
    (L.star v).n1 s = L.slots v 1+L.slots v 2+L.slots v 4 ∧
    (L.star v).n2 s = L.slots v 3+L.slots v 5+L.slots v 6 := by
  have x := L.slotCommon v hv 0
  have y := L.slotCommon v hv 1
  have z := L.slotCommon v hv 2
  have d := L.normalDegree v hv
  have p := L.neighborSlots v 0
  have q := L.neighborSlots v 3
  norm_num [eight,wt,bit] at x y z d p q
  unfold Star.n1 Star.n2 Star.need Star.r star
  norm_num [wt,bit]
  omega

lemma starCount (v : V) (hv : v ∈ normals G) (r : ℤ) (lo : 0 ≤ r) (hi : r ≤ 3) :
    (L.star v).n s r = neighbors G v r := by
  obtain ⟨x,y⟩ := L.starN v hv
  rw [L.neighborSlots v r]
  interval_cases r
  · exact L.neighborSlots v 0
  · norm_num [Star.n,eight,wt,bit,x]
  · norm_num [Star.n,eight,wt,bit,y]
  · exact L.neighborSlots v 3

lemma starCapacity (v : V) (hv : v ∈ normals G) : (L.star v).capacity s := by
  have bounds (m : ℤ) (a : 0 ≤ m) (b : m ≤ 7) :
      0 ≤ L.slots v m ∧ L.slots v m ≤ (L.star v).room s m := L.capacity v hv m a b
  have d := bounds 0 (by decide) (by decide)
  have f := bounds 7 (by decide) (by decide)
  have i := bounds 1 (by decide) (by decide)
  have j := bounds 2 (by decide) (by decide)
  have k := bounds 4 (by decide) (by decide)
  have l := bounds 3 (by decide) (by decide)
  have m := bounds 5 (by decide) (by decide)
  have z := bounds 6 (by decide) (by decide)
  have p : (L.star v).n0 = L.slots v 0 := by
    change neighbors G v 0 = _
    rw [L.neighborSlots]
    norm_num [eight,wt,bit]
  have q : (L.star v).n3 = L.slots v 7 := by
    change neighbors G v 3 = _
    rw [L.neighborSlots]
    norm_num [eight,wt,bit]
  have := L.starN v hv
  unfold Star.capacity; omega

lemma starSize (v : V) (hv : v ∈ normals G) : (L.star v).B ≤ (L.star v).r := by
  have h := normalLoss G L.roster.loss v (normal G hv)
  rw [L.normalKind v (normal G hv)] at h
  rw [L.starB]; exact h

lemma starMember (v : V) (hv : v ∈ normals G) : 0 < s.pop (L.mask v) := by
  obtain ⟨a,b⟩ := L.mask_range v
  rw [← L.populations _ a b,number]
  exact_mod_cast card_pos.mpr (show (L.fiber (L.mask v)).Nonempty from
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
