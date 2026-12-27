module
public import LeapsInBounds.Proofs.BookRamsey915.Tops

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
variable {G} (L : Label G finalShape)

include L in
lemma lightBound {v w : V} (p : Pair G v w) : light G v ≤ G.E v w := by
  have n : 0 ≤ ∑ i ∈ layer G 1, G.A v i*G.loss i :=
    sum_nonneg fun i _ => mul_nonneg (G.an _ _) (L.roster.triple.loss_nonneg _)
  have := L.peakEquation p
  omega

include L in
lemma lightSeen {v w : V} (p : v ∈ layer G 3) (q : w ∈ layer G 3) :
    G.seen v w ≤ light G v := by
  rw [seen,act,L.splitSum,sumLayers G L.roster.loss]
  have z0 : (∑ i ∈ layer G 0, G.A w i*G.E v i) = 0 := sum_eq_zero fun i hi => by
    rw [G.E_symm v i,vanish G hi v,mul_zero]
  have z2 : (∑ i ∈ layer G 2, G.A w i*G.E v i) = 0 := sum_eq_zero fun i hi => by
    rw [L.topMid q i hi,zero_mul]
  have z3 : (∑ i ∈ layer G 3, G.A w i*G.E v i) = 0 := sum_eq_zero fun i hi => by
    rw [L.topTop q i hi,zero_mul]
  simp only [L.noLow v p,mul_zero,sum_const_zero,z0,z2,z3,add_zero,zero_add]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one w i; omega)

include L in
lemma redPeak {v w : V} (p : Pair G v w) : G.red v ≤ G.E v w :=
  (L.lightSeen p.first p.first).trans (L.lightBound p)

include L in
lemma peakU {v w : V} (p : Pair G v w) :
    H G (some v) (some w) ≤ 7*G.E v w-6 := by
  have a := (L.lightSeen p.first p.second).trans (L.lightBound p)
  rw [hOrd,d,normal G (layerNorm G p.first),normal G (layerNorm G p.second),layerW G p.first]
  linarith only [a]

include L in
lemma midU {v w i : V} (p : Pair G v w) (a : i ∈ layer G 2) :
    H G (some i) (some v) ≤ 3*G.E i v+6-2*G.E v w := by
  have iw : i ≠ w := by
    have := layerW G p.second; have := layerW G a; intro h; subst i; omega
  have z (j : V) (_ : j ∈ univ) :
      G.A i j*G.E v j+(if i = j then G.E v i else 0)+(if w = j then G.E v w else 0) ≤
      G.E v j := by
    by_cases h : j = i
    · subst j; simp [iw.symm,G.loopless]
    by_cases k : j = w
    · subst j; simp [iw,G.symm i w,L.topMid p.second i a]
    rw [ite_eq_right (Ne.symm h),ite_eq_right (Ne.symm k),add_zero,add_zero]
    exact mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one i j; omega)
  have b := sum_le_sum z
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ i),
    ite_eq_left (mem_univ w)] at b
  change G.seen v i+G.E v i+G.E v w ≤ G.w v at b
  rw [H,Five.symDB,← H,hOrd,d,normal G (layerNorm G p.first),normal G (layerNorm G a),
    G.E_symm i v]
  linarith only [b,layerW G p.first]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
