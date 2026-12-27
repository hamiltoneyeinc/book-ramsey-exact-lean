module
public import LeapsInBounds.Proofs.BookRamsey915.TriCycles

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

def threeSum (f : Axis → ℤ) := f 0+f 1+f 2
def sides (f : Axis → Axis → ℤ) := f 0 1+f 0 2+f 1 2
def wedge (s : Shape) (p : Star) :=
  threeSum fun j => threeSum fun k => p.e j*p.e k*s.E j k

lemma three_sum (f : Axis → ℤ) : threeSum f = ∑ j, f j := (Label.sum3 f).symm

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma selected (j : Axis) :
    2*(s.x*s.y*s.z)+2*(∑ v ∈ normals G, ∑ k, prod3 G (L.atLow j) (L.atLow k) v)
      ≤ triangle G (L.atLow j) := by
  let i := L.atLow j
  have b : (∑ l, ∑ k, prod3 G i (L.atLow l) (L.atLow k)) = 2*(s.x*s.y*s.z) := by
    unfold i prod3
    simp only [L.lowEdge,sum3]
    fin_cases j <;> norm_num [Shape.E] <;> ring
  have split (p) : (∑ k, prod3 G i p k) =
      (∑ v ∈ normals G, prod3 G i p v)+(∑ k, prod3 G i p (L.atLow k)) :=
    L.splitSum (prod3 G i p)
  change _ ≤ ∑ l, ∑ k, prod3 G i l k
  rw [L.splitSum]
  simp only [split,sum_add_distrib,b]
  have z : 0 ≤ ∑ v ∈ normals G, ∑ u ∈ normals G, prod3 G i v u := by
    exact sum_nonneg fun v _ => sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (G.E_nonneg _ _) (G.E_nonneg _ _)) (G.E_nonneg _ _)
  have e : (∑ v ∈ normals G, ∑ k, prod3 G i v (L.atLow k)) =
      (∑ v ∈ normals G, ∑ k, prod3 G i (L.atLow k) v) :=
    sum_congr rfl fun v _ => sum_congr rfl fun k _ => swap3 G i v _
  rw [e,sum_comm (f := fun k v => prod3 G i (L.atLow k) v)]
  unfold i at *
  linarith only [z]

lemma hTri : 24*(s.x*s.y*s.z)+8*(∑ v ∈ normals G, wedge s (L.star v)) ≤
    4*∑ j, triangle G (L.atLow j) := by
  have z := sum_le_sum (s := univ) fun j _ => L.selected j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_comm (f := fun j v => ∑ k, prod3 G (L.atLow j) (L.atLow k) v)] at z
  have e (v) : wedge s (L.star v) = ∑ j, ∑ k, prod3 G (L.atLow j) (L.atLow k) v := by
    simp only [wedge,three_sum,star]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [prod3,L.lowEdge,G.E_symm v (L.atLow j),G.E_symm v (L.atLow k)]
    ring
  simp only [e]
  rw [show (univ : Finset Axis).card = 3 by decide] at z
  push_cast at z
  linarith only [z]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
