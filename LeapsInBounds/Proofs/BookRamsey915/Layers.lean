module
public import LeapsInBounds.Proofs.BookRamsey915.NormalEquations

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

def mid : Kind := ⟨0,2⟩
def peak : Kind := ⟨0,3⟩
def bottom : Kind := ⟨1,3⟩

lemma layerKind {i : V} {r : ℤ} (h : i ∈ layer G r) : kind G i = ⟨0,r⟩ :=
  (mem_filter.mp h).2

lemma layerNorm {i : V} {r : ℤ} (h : i ∈ layer G r) : i ∈ normals G :=
  mem_filter.mpr ⟨mem_univ _,congrArg Kind.x (layerKind G h)⟩

lemma layerSize (r : ℤ) : ((layer G r).card:ℤ) = Three.count G 0 (2*r) := count G 0 r

lemma layerW {i : V} {r : ℤ} (h : i ∈ layer G r) : G.w i = 2*r := by
  rw [← twiceR,layerKind G h]

lemma vanish {i : V} (h : i ∈ layer G 0) : ∀ j, G.E i j = 0 := by
  have v := layerW G h
  exact fun j => (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E i)
    (fun k _ => G.E_nonneg i k)).mp (by change G.w i = 0; omega) j (mem_univ _)

lemma typeRange (t : G.T 23 = -3) (v : V) (x : G.low v = 0) :
    0 ≤ (kind G v).r ∧ (kind G v).r ≤ 3 := by
  have := Three.types G t v
  have := twiceR G v
  omega

lemma sumLayers (t : G.T 23 = -3) (f : V → ℤ) :
    (∑ i ∈ normals G, f i) = (∑ i ∈ layer G 0, f i)+(∑ i ∈ layer G 1, f i)+
    (∑ i ∈ layer G 2, f i)+(∑ i ∈ layer G 3, f i) := by
  simp only [normals,layer,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := Three.types G t i
  rcases h with ⟨x,a|a|a|a⟩|⟨x,y⟩
  all_goals first | (norm_num [kind,x,a]) | (norm_num [kind,x])

lemma layerQ (t : G.T 23 = -3) {i : V} {r : ℤ} (h : i ∈ layer G r) : G.q i = r := by
  rw [qRow,t,normal G (layerNorm G h),layerKind G h]
  norm_num

lemma blueLayer {i : V} {r : ℤ} (h : neighbors G i r = 0) (u : V) (hu : u ∈ layer G r) :
    G.A i u = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun j _ => G.an i j)).mp h u hu

def finalShape : Shape := ⟨3,2,1,1,1⟩

namespace Label
variable {G} (L : Label G finalShape)

include L in
lemma sizes : (layer G 0).card = 2 ∧ (layer G 1).card = 30 ∧
    (layer G 2).card = 12 ∧ (layer G 3).card = 2 := by
  have c := L.census
  have a := layerSize G 0
  have b := layerSize G 1
  have d := layerSize G 2
  have e := layerSize G 3
  norm_num [c.normal0,c.normal2,c.normal4,c.normal6,Shape.b,finalShape] at a b d e
  omega

lemma fullMask (v : V) (h : v ∈ layer G 3) : L.mask v = 7 := by
  have a := layerQ G L.roster.loss h
  rw [L.roster.q] at a
  have := G.zero_one v L.i
  have := G.zero_one v L.j
  have := G.zero_one v L.k
  unfold mask; omega

lemma fullAdj (v : V) (h : v ∈ layer G 3) (j : Axis) : G.A v (L.atLow j) = 1 := by
  rw [← L.mark,L.fullMask v h]; fin_cases j <;> decide

include L in
lemma topRow (v : V) (h : v ∈ layer G 3) :
    G.loss v = 0 ∧ neighbors G v 0 = 2 ∧ neighbors G v 1 = 18 ∧
      neighbors G v 2 = 0 ∧ neighbors G v 3 = 0 := by
  have n := layerNorm G h
  have size := L.starCapacity v n
  have u := L.starCount v n 1 (by decide) (by decide)
  have w := L.starCount v n 2 (by decide) (by decide)
  have e := L.starB v
  have r := L.roster.triple.loss_nonneg v
  obtain ⟨a,b,c,_,d,f,_⟩ := size
  norm_num [Star.n,Star.n1,Star.n2,Star.need,Star.r,Star.room,Star.B,star,
    L.fullMask v h,internalSeen,finalShape,Shape.pop,Shape.A,wt,bit] at a b c u w d e f
  omega

lemma noLow (v : V) (h : v ∈ layer G 3) (j : Axis) : G.E v (L.atLow j) = 0 := by
  have := L.roster.triple.part _ v (L.low j)
  rw [(L.topRow v h).1,G.E_symm] at this
  exact le_antisymm this (G.E_nonneg _ _)

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
