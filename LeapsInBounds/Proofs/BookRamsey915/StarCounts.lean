module
public import LeapsInBounds.Proofs.BookRamsey915.Masks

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

def layer (r : ℤ) := univ.filter fun v => kind G v = ⟨0,r⟩
def neighbors (v : V) (r : ℤ) := ∑ u ∈ layer G r, G.A v u

lemma neighborSum (v : V) (r : ℤ) :
    neighbors G v r = ∑ u ∈ normals G, if (kind G u).r = r then G.A v u else 0 := by
  rw [← sum_filter]
  have e : layer G r = (normals G).filter fun u => (kind G u).r = r := by
    ext u
    unfold layer normals
    rw [mem_filter,mem_filter,mem_filter]
    simp [kind]
  rw [neighbors,e]

namespace Label
variable {G} {s : Shape} (L : Label G s)

def slots (v : V) (m : ℤ) := ∑ u ∈ L.fiber m, G.A v u

lemma capacity (v : V) (hv : v ∈ normals G) (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ 7) :
    0 ≤ L.slots v m ∧ L.slots v m ≤ s.pop m-(if L.mask v = m then 1 else 0) := by
  refine ⟨sum_nonneg fun u _ => G.an v u,?_⟩
  have p := sum_le_sum (s := L.fiber m) fun u _ =>
    (show G.A v u+(if v = u then 1 else 0) ≤ 1 by
      split
      next h => subst u; rw [G.loopless]; decide
      have := G.zero_one v u; omega)
  rw [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul,mul_one] at p
  have e : v ∈ L.fiber m ↔ L.mask v = m := by simp [fiber,hv]
  rw [← L.populations m lo hi,number,slots]
  simp only [e] at p
  omega

lemma groupSlots (v : V) (f : ℤ → ℤ) : (∑ u ∈ normals G, G.A v u*f (L.mask u)) =
    eight fun m => L.slots v m*f m := by
  rw [L.byMask]
  have e (m : ℤ) : (∑ u ∈ L.fiber m, G.A v u*f (L.mask u)) = L.slots v m*f m := by
    rw [slots,sum_mul]
    exact sum_congr rfl fun u hu => by rw [show L.mask u = m from (mem_filter.mp hu).2]
  simp only [e]

lemma neighborSlots (v : V) (r : ℤ) :
    neighbors G v r = eight fun m => L.slots v m*(if wt m = r then 1 else 0) := by
  rw [neighborSum,← L.groupSlots v (fun m => if wt m = r then 1 else 0)]
  refine sum_congr rfl fun u hu => ?_
  rw [L.normalKind u (normal G hu)]
  dsimp; split <;> simp

lemma lowSlots (j : Axis) (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ 7) :
    L.slots (L.atLow j) m = s.pop m*bit m j := by
  have e (v) (hv : v ∈ L.fiber m) : G.A (L.atLow j) v = bit m j := by
    rw [G.symm,← L.mark,show L.mask v = m from (mem_filter.mp hv).2]
  rw [slots,sum_congr rfl e,sum_const,nsmul_eq_mul,← L.populations m lo hi,number]

lemma normalDegree (v : V) (hv : v ∈ normals G) :
    eight (L.slots v) = 23-wt (L.mask v) := by
  have h := G.degree v
  rw [deg,L.splitSum,normal G hv] at h
  have m := L.groupSlots v (fun _ => 1)
  simp only [mul_one] at m
  rw [sum3] at h
  rw [← m,wt,L.mark,L.mark,L.mark]
  omega

def internalSeen (s : Shape) (m : ℤ) (j : Axis) :=
  s.A 0 j*bit m 0+s.A 1 j*bit m 1+s.A 2 j*bit m 2

lemma slotCommon (v : V) (hv : v ∈ normals G) (j : Axis) :
    (eight fun m => L.slots v m*bit m j) =
    12-4*bit (L.mask v) j-G.E v (L.atLow j)-internalSeen s (L.mask v) j := by
  have a : v ≠ L.atLow j := by
    intro e; have x := normal G hv; rw [e,L.low] at x; contradiction
  have d := common G v (L.atLow j)
  rw [A2,L.splitSum,normal G hv,L.low,ite_eq_right a] at d
  simp only [L.lowAdj,sum3] at d
  rw [← L.groupSlots v (fun m => bit m j)]
  simp only [L.mark,internalSeen]
  linarith only [d]

include L in
lemma external (v : V) :
    (∑ u ∈ normals G, G.E v u) = G.w v-G.loss v := by
  rw [w,L.splitSum,sum3,L.roster.mass]
  change _ = _ + (G.E v L.i+G.E v L.j+G.E v L.k) - _
  ring

lemma redExternal (v : V) :
    (∑ u ∈ normals G, G.A v u*G.E v u) =
      G.red v - ∑ j, G.A v (L.atLow j)*G.E v (L.atLow j) := by
  rw [red,seen,act,L.splitSum,add_sub_cancel_right]

lemma redRange (v : V) :
    let X := ∑ j, G.A v (L.atLow j)*G.E v (L.atLow j)
    X ≤ G.red v ∧ G.red v ≤ G.w v-G.loss v+X := by
  have n : (0:ℤ) ≤ ∑ u ∈ normals G, G.A v u*G.E v u :=
    sum_nonneg fun u _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)
  have p := sum_le_sum (s := normals G) fun u _ =>
    mul_le_of_le_one_left (G.E_nonneg v u) (show G.A v u ≤ 1 by have := G.zero_one v u; omega)
  rw [L.redExternal] at n p
  rw [L.external] at p
  dsimp only; omega

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
