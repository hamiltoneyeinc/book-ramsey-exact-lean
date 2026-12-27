module
public import LeapsInBounds.Proofs.BookRamsey915.Arc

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

def lowTriangles (s : Shape) :=
  triPart s Kind.x + ({ normal := fun p => -8*wedge s p, low := fun _ _ => -8*(s.x*s.y*s.z) } : Ledger)

def displacement (s : Shape) : Ledger where
  normal p := 3*errorCap p
  hh j k u := -|u-4-3*s.E j k|

def peakBudget (s : Shape) (d : ℤ) :=
  points s (fun i _ _ => if i = peak then d else 0) +
  arrows s (fun i j _ e _ => if i = peak ∧ j = unitId then -e else 0) +
    {normal := fun p => if p.r = 1 then -(p.B*p.n3) else 0 : Ledger}

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma selectedEval : 0 ≤ Ledger.eval L (lowTriangles s) := by
  rw [lowTriangles,Ledger.add,triEval]
  simp only [Ledger.eval,vx,L.sum,← mul_sum,sum_const_zero,add_zero,sides,sum_const,
    nsmul_eq_mul]
  have z := L.hTri
  norm_num [Axis] at z ⊢
  linarith only [z]

lemma dispEval (t : s.a = 3) : 0 ≤ Ledger.eval L (displacement s) := by
  simp only [Ledger.eval,displacement,← mul_sum,sum_const_zero,add_zero,sides]
  have h := L.hh t
  unfold sides at h
  linarith only [h]

end Label

lemma layerSum (r : ℤ) (f : V → ℤ) :
    (∑ i ∈ normals G, if radius G i = r then f i else 0) = ∑ i ∈ layer G r, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  unfold normals layer
  rw [mem_filter,mem_filter,mem_filter]
  simp [radius,kind]

lemma peakEval {s : Shape} {d : ℤ} (L : Branch G s d) (f : 0 ≤ d) :
    Ledger.eval L.toLabel (peakBudget s d) = 0 := by
  have x := L.isFinal f
  subst s
  rw [peakBudget,Ledger.add,Ledger.add,L.toLabel.pts,L.toLabel.arcs]
  have e : (∑ i, if kind G i = peak then d else 0) = 2*d := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change (↑(layer G 3).card:ℤ)*d = _
    rw [L.toLabel.sizes.2.2.2]; norm_num
  have h (i) : (∑ j ∈ J i, if kind G i = peak ∧ kind G j = unitId then -G.E i j else 0) =
      if kind G i = peak then -light G i else 0 := by
    rw [sum_erase_eq_sub (mem_univ _)]
    by_cases v : kind G i = peak
    · simp [v,light,unitId,layer,← sum_filter,Five.zeroE]
    simp [v]
  have w (i) (hi : i ∈ normals G) :
      (if (L.star i).r = 1 then -((L.star i).B*(L.star i).n3) else 0) =
      if radius G i = 1 then -(G.loss i*neighbors G i 3) else 0 := by
    rw [L.normalRad i hi,L.starB]; rfl
  simp only [e,h,Ledger.eval,add_zero,sum_const_zero,sides]
  rw [sum_congr rfl w,layerSum,← sum_filter,sum_neg_distrib,sum_neg_distrib]
  have z := L.lightRows f
  change 2*d + -(∑ i ∈ layer G 3, light G i) + -(∑ i ∈ layer G 1, G.loss i * neighbors G i 3) = 0
  linarith only [z]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
