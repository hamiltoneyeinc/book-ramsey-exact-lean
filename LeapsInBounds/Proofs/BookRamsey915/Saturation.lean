module
public import LeapsInBounds.Proofs.BookRamsey915.Star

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

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma saturated (j : Axis) (f : s.B j = s.H j-1) (v : V)
    (n : G.low v = 0) (e : 0 < G.E v (L.atLow j))
    (c : V) (x : G.low c = 0) (z : G.w c = 0) : G.A v c = 1 := by
  let i := L.atLow j
  have a : G.low i = 1 := L.low j
  have u : G.x (2*↑(9:ℕ)+5) c = 0 := by unfold BookGraph.low at x; omega
  have y : G.x (2*↑(9:ℕ)+5) i = -1 := by unfold BookGraph.low at a; omega
  have b := G.clean_neighbourhood c u z i
  have t := G.three_clean_internal (by decide) L.roster.loss c u z
  rw [y,((t.1 i y).1)] at b
  have m : G.w i = 2*s.H j := by rw [← twiceR,L.lowKind]
  have k : G.loss i = s.H j-1 := (L.lowB j).trans f
  have bound (p) : G.E i p*G.low p+G.A c p*G.E i p ≤ G.E i p := by
    rcases L.roster.triple.bit p with d|d
    · simp only [d,mul_zero,zero_add]
      exact mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one c p; omega)
    rw [d,(t.1 p (by unfold BookGraph.low at d; omega)).1]; simp
  have h := sat bound (by
    rw [sum_add_distrib]
    change G.w i ≤ G.loss i + _
    linarith only [m,b,k]) v
  rw [n,G.E_symm i v] at h
  rw [G.symm]
  change 0 < G.E v i at e
  rcases G.zero_one c v with d|d
  · rw [d] at h; omega
  exact d

lemma saturation (v : V) (hv : v ∈ normals G) (j : Axis)
    (p : 0 < (L.star v).e j) (f : s.B j = s.H j-1) : (L.star v).n0 = s.c := by
  have h (u) (hu : u ∈ layer G 0) : G.A v u = 1 := by
    have d := (mem_filter.mp hu).2
    have a := twiceR G u
    rw [d] at a
    exact L.saturated j f v (normal G hv) p u (congrArg Kind.x d) a.symm
  change neighbors G v 0 = _
  rw [neighbors,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_one]
  change population G ⟨0,0⟩ = _
  rw [count]
  exact L.census.normal0

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
