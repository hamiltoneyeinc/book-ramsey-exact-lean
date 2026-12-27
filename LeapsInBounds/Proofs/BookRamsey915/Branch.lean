module
public import LeapsInBounds.Proofs.BookRamsey915.LabeledSpectrum
public import LeapsInBounds.Proofs.BookRamsey915.LastBlue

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

structure Branch (s : Shape) (d : ℤ) extends Label G s where
  final : s = finalShape → 0 ≤ d ∧ d ≤ 2 ∧ ∃ v w, Pair G v w ∧ G.E v w = d
  ordinary : s ≠ finalShape → d = -1

theorem branch {s : Shape} (L : Label G s) : ∃ d, Nonempty (Branch G s d) := by
  by_cases f : s = finalShape
  · subst s
    obtain ⟨v,w,p⟩ := L.pairExists
    exact ⟨G.E v w,⟨L,fun _ => ⟨G.E_nonneg _ _,(L.miss p).1,v,w,p,rfl⟩,
      fun a => absurd rfl a⟩⟩
  exact ⟨-1,⟨L,fun e => absurd e f,fun _ => rfl⟩⟩

namespace Branch
variable {G} {s : Shape} {d : ℤ} (L : Branch G s d)

include L in
lemma isFinal (f : 0 ≤ d) : s = finalShape := by
  by_contra x
  have := L.ordinary x; omega

include L in
lemma byPeak (f : 0 ≤ d) {i : V} (a : i ∈ layer G 3) :
    ∃ j, Pair G i j ∧ G.E i j = d := by
  obtain ⟨u,v,p,x⟩ := (L.final (L.isFinal f)).2.2
  rcases p.only i a with rfl|rfl
  · exact ⟨v,p,x⟩
  · exact ⟨u,p.swap,(G.E_symm _ _).trans x⟩

include L in
lemma lightRows (f : 0 ≤ d) :
    (∑ i ∈ layer G 3, light G i) + (∑ i ∈ layer G 1, G.loss i * neighbors G i 3) = 2*d := by
  have e := L.isFinal f
  subst s
  have m (i) (hi : i ∈ layer G 3) :
      light G i+(∑ j ∈ layer G 1, G.A i j*G.loss j) = d := by
    obtain ⟨j,p,x⟩ := L.byPeak f hi
    exact (L.toLabel.peakEquation p).trans x
  have v := sum_congr rfl m
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,L.toLabel.sizes.2.2.2,sum_comm
    (f := fun i j => G.A i j*G.loss j)] at v
  push_cast at v
  rw [← v]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [neighbors,mul_sum]
  exact sum_congr rfl fun j _ => by rw [G.symm,mul_comm]

include L in
lemma specialRed (d2 : d = 2) (R : G.redMass = 124) :
    (∑ i ∈ layer G 1, G.red i) = 60 ∧ (∑ i ∈ layer G 3, G.red i) = 4 ∧
    (∑ i, ∑ j ∈ J i, mm G i j) = 2 ∧
    ∀ i, G.low i = 1 → G.red i = 6 := by
  have f := L.isFinal (by omega)
  subst s
  obtain ⟨v,w,p,u⟩ := (L.final rfl).2.2
  rw [d2] at u
  let t := L.toLabel
  have z := t.lastBlue p u R
  have a (i) (hi : i ∈ layer G 1) : G.red i = 2 :=
    (t.paidRed p u R i (.inl hi)).trans (layerW G hi)
  refine ⟨?_,?_,t.mmOne p u R,?_⟩
  · rw [sum_congr rfl a,sum_const,nsmul_eq_mul,t.sizes.2.1]; norm_num
  · rw [p.sum,z.1,z.2.1]; decide
  intro i hi
  rw [t.paidRed p u R i (.inr hi)]
  have m : i ∈ ({t.i,t.j,t.k} : Finset V) := by
    rw [← t.roster.lows]; exact mem_filter.mpr ⟨mem_univ _,hi⟩
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact t.lowWeight 0
  · exact t.lowWeight 1
  · exact t.lowWeight 2

end Branch
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
