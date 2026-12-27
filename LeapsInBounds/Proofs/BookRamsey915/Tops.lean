module
public import LeapsInBounds.Proofs.BookRamsey915.Layers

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

structure Pair (v w : V) : Prop where
  ne : v ≠ w
  all : layer G 3 = {v,w}

namespace Pair
variable {G} {v w : V} (p : Pair G v w)
include p

lemma first : v ∈ layer G 3 := by simp [p.all]
lemma second : w ∈ layer G 3 := by simp [p.all]
lemma swap : Pair G w v := ⟨p.ne.symm,p.all.trans (pair_comm _ _)⟩
lemma sum (f : V → ℤ) : (∑ i ∈ layer G 3, f i) = f v+f w := by simp [p.all,p.ne]
lemma only (i : V) (h : i ∈ layer G 3) : i = v ∨ i = w := by simpa [p.all] using h

end Pair

namespace Label
variable {G} (L : Label G finalShape)

include L in
lemma pairExists : ∃ v w, Pair G v w := by
  obtain ⟨v,w,ne,r⟩ := card_eq_two.mp L.sizes.2.2.2
  exact ⟨v,w,ne,r⟩

include L in
lemma topMid {v : V} (h : v ∈ layer G 3) (i : V) (a : i ∈ layer G 2) :
    G.A v i = 0 := blueLayer G (L.topRow v h).2.2.2.1 i a

include L in
lemma topTop {v : V} (h : v ∈ layer G 3) (i : V) (a : i ∈ layer G 3) :
    G.A v i = 0 := blueLayer G (L.topRow v h).2.2.2.2 i a

include L in
lemma miss {v w : V} (p : Pair G v w) : G.E v w ≤ 2 ∧
    (G.E v w = 2 → ∀ i ∈ layer G 1, G.A v i+G.A w i ≥ 1) := by
  let f (i : V) := 1-G.A v i-G.A w i+G.A v i*G.A w i
  have n (i : V) : 0 ≤ f i := by
    rcases G.zero_one v i with a|a <;> rcases G.zero_one w i with b|b <;> simp [f,a,b]
  have s : (∑ i, f i) = 16-G.E v w := by
    have d := G.degree v
    have e := G.degree w
    have a := common G v w
    have x := normal G (layerNorm G p.first)
    have y := normal G (layerNorm G p.second)
    rw [x,y,L.topTop p.first w p.second,ite_eq_right p.ne,A2] at a
    simp_rw [G.symm _ w] at a
    unfold deg at d e
    simp only [f,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin]
    norm_num at d e a ⊢
    linarith
  have l : (∑ i ∈ layer G 2, f i) = 12 := by
    have r (i) (hi : i ∈ layer G 2) : f i = 1 := by
      simp [f,L.topMid p.first i hi,L.topMid p.second i hi]
    rw [sum_congr rfl r,sum_const,nsmul_eq_mul,L.sizes.2.2.1]; norm_num
  have r : (∑ i ∈ layer G 3, f i) = 2 := by
    have r (i) (hi : i ∈ layer G 3) : f i = 1 := by
      simp [f,L.topTop p.first i hi,L.topTop p.second i hi]
    rw [sum_congr rfl r,sum_const,nsmul_eq_mul,L.sizes.2.2.2]; norm_num
  rw [L.splitSum,sumLayers G L.roster.loss,l,r] at s
  have a : 0 ≤ ∑ i ∈ layer G 0, f i := sum_nonneg fun i _ => n i
  have b : 0 ≤ ∑ i ∈ layer G 1, f i := sum_nonneg fun i _ => n i
  have c : 0 ≤ ∑ j, f (L.atLow j) := sum_nonneg fun i _ => n _
  refine ⟨by omega,?_⟩
  intro t i hi
  have h := single_le_sum (f := f) (fun j _ => n j) hi
  have x : f i = 0 := by have := n i; omega
  unfold f at x
  rcases G.zero_one v i with u|u <;> rcases G.zero_one w i with d|d <;> rw [u,d] at x ⊢ <;> omega

include L in
lemma seesTop {v w : V} (p : Pair G v w) (e : G.E v w = 2) (i : V) (hi : i ∈ layer G 1) :
    0 < neighbors G i 3 := by
  rw [neighbors,p.sum,G.symm i v,G.symm i w]
  have := (L.miss p).2 e i hi
  omega

end Label

def light (v : V) := ∑ i ∈ layer G 1, G.E v i

namespace Label
variable {G} (L : Label G finalShape)

include L in
lemma peakEquation {v w : V} (p : Pair G v w) :
    light G v+(∑ i ∈ layer G 1, G.A v i*G.loss i) = G.E v w := by
  have n := normal G (layerNorm G p.first)
  have e := L.eq v n
  have m := L.external v
  have x := L.topRow v p.first
  have y := layerW G p.first
  rw [layerKind G p.first,x.1] at e
  rw [y,x.1,sumLayers G L.roster.loss,p.sum,Five.zeroE] at m
  rw [act,L.splitSum,sumLayers G L.roster.loss] at e
  have msum := L.splitSum (fun i => G.E v i*G.q i)
  rw [sumLayers G L.roster.loss] at msum
  rw [BookGraph.mass,msum] at e
  have z (i) (hi : i ∈ layer G 0) : G.loss i = 0 := by simp [loss,BookGraph.mass,vanish G hi]
  have z0 : (∑ i ∈ layer G 0, G.E v i) = 0 :=
    sum_eq_zero fun i hi => (G.E_symm v i).trans (vanish G hi v)
  have z1 : (∑ i ∈ layer G 0, G.A v i*G.loss i) = 0 :=
    sum_eq_zero fun i hi => by rw [z i hi,mul_zero]
  have z2 : (∑ i ∈ layer G 2, G.A v i*G.loss i) = 0 :=
    sum_eq_zero fun i hi => by rw [L.topMid p.first i hi,zero_mul]
  have z3 : (∑ i ∈ layer G 3, G.A v i*G.loss i) = 0 :=
    sum_eq_zero fun i hi => by rw [L.topTop p.first i hi,zero_mul]
  have mass (r : ℤ) : (∑ i ∈ layer G r, G.E v i*G.q i) = (∑ i ∈ layer G r, G.E v i)*r := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [layerQ G L.roster.loss hi]
  rw [z1,z2,z3,mass,mass,mass,mass,p.sum,Five.zeroE] at e
  rw [z0] at m
  simp only [L.fullAdj v p.first,L.noLow v p.first,L.lowB,sum3] at e
  norm_num [Shape.B,Shape.E,finalShape] at e
  unfold light
  linarith only [e,m]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
