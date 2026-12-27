module
public import LeapsInBounds.Proofs.BookRamsey915.LayerLines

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

def normalEq (s : Shape) (a : ℤ) : Ledger where
  normal p := -(p.B*p.n s a)+
    if p.r = a then 6+2*s.a-6*p.r-p.B-threeSum (fun j => s.B j*bit p.mask j) else 0
  nn i j _ e _ := if i = a then e*j else 0
  lh i j _ e _ := if i = a then e*(s.H j-1) else 0

def initialU (s : Shape) (p : Star) (j : Axis) :=
  1+3*(2*bit p.mask j-1)+5*p.e j-2*s.H j+2*threeSum (fun k => s.E j k*bit p.mask k)

def mixedLine (s : Shape) (a : ℤ) (j : Axis) : Ledger where
  normal p := -(2*p.e j*p.n s a) - if p.r = a then initialU s p j else 0
  lh r k _ _ u := if r = a ∧ k = j then u else 0

lemma transport (a : ℤ) (f : V → ℤ) :
    (∑ i ∈ layer G a, ∑ j ∈ normals G, G.A i j*f j) =
    ∑ j ∈ normals G, f j*neighbors G j a := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [neighbors,mul_sum]
    exact sum_congr rfl fun i _ => by rw [G.symm,mul_comm]

namespace Label
variable {G} {s : Shape} (L : Label G s)

include L in
lemma ordinaryQ (i : V) (x : i ∈ normals G) : G.q i = radius G i := by
  rw [qRow,L.roster.loss,normal G x,radius]; norm_num

lemma eqRow (i : V) (x : i ∈ normals G) :
    (∑ j ∈ normals G, G.A i j*G.loss j) =
    (∑ j ∈ (normals G).erase i, G.E i j*radius G j)+
    (∑ j, G.E i (L.atLow j)*(s.H j-1))+
    (6+2*s.a-6*radius G i-G.loss i-threeSum (fun j => s.B j*bit (L.mask i) j)) := by
  have e := L.eq i (normal G x)
  rw [act,L.splitSum,BookGraph.mass,L.splitSum] at e
  have q (j) (y : j ∈ normals G) : G.E i j*G.q j = G.E i j*radius G j := by rw [L.ordinaryQ j y]
  rw [sum_congr rfl q] at e
  simp only [L.lowB,L.lowQ] at e
  rw [sum_erase_eq_sub x,Five.zeroE,zero_mul,sub_zero,three_sum]
  simp only [L.mark,mul_comm (s.B _)]
  unfold radius at *
  linarith only [e]

lemma normalEval (a : ℤ) (lo : 0 ≤ a) (hi : a ≤ 3) : Ledger.eval L (normalEq s a) = 0 := by
  have v := sum_congr (s₁ := layer G a) rfl fun i h => L.eqRow i (layerNorm G h)
  rw [transport G a G.loss,sum_add_distrib,sum_add_distrib] at v
  have n (i) (x : i ∈ normals G) :
      -( (L.star i).B*(L.star i).n s a)+(if (L.star i).r = a then
        6+2*s.a-6*(L.star i).r-(L.star i).B-threeSum (fun j => s.B j*bit (L.star i).mask j) else 0) =
      -(G.loss i*neighbors G i a)+(if radius G i = a then
        6+2*s.a-6*radius G i-G.loss i-threeSum (fun j => s.B j*bit (L.mask i) j) else 0) := by
    rw [L.starCount i x a lo hi,L.starB,← L.normalRad i x]; rfl
  simp only [Ledger.eval,normalEq,sides,sum_const_zero,add_zero]
  rw [sum_congr rfl n,sum_add_distrib,sum_neg_distrib]
  simp only [← ite_sum_zero,layerSum]
  linarith only [v]

lemma crossU (v : V) (x : v ∈ normals G) (j : Axis) :
    U G v (L.atLow j) = initialU s (L.star v) j +
      2*(∑ u ∈ normals G, G.A v u*G.E (L.atLow j) u) := by
  have a : L.atLow j ≠ v := by
    intro e; have y := normal G x; rw [← e,L.low] at y; contradiction
  rw [Usymm,U,L.lowU j v a,normal G x,seen,act,L.splitSum,initialU,three_sum]
  simp only [star,L.lowEdge,L.mark,G.E_symm v (L.atLow j),G.symm v (L.atLow j)]
  simp only [mul_comm (s.E j _)]
  ring

lemma mixEval (a : ℤ) (lo : 0 ≤ a) (hi : a ≤ 3) (j : Axis) :
    Ledger.eval L (mixedLine s a j) = 0 := by
  have v := sum_congr (s₁ := layer G a) rfl fun i h => L.crossU i (layerNorm G h) j
  rw [sum_add_distrib,← mul_sum,transport] at v
  have n (i) (x : i ∈ normals G) :
      -(2*(L.star i).e j*(L.star i).n s a) - (if (L.star i).r = a then initialU s (L.star i) j else 0) =
      -(2*(G.E (L.atLow j) i*neighbors G i a)) - (if radius G i = a then initialU s (L.star i) j else 0) := by
    rw [L.starCount i x a lo hi,← L.normalRad i x,mul_assoc,G.E_symm (L.atLow j) i]; rfl
  have e (i) (_ : i ∈ normals G) :
      (∑ k, if radius G i = a ∧ k = j then U G i (L.atLow k) else 0) =
      if radius G i = a then U G i (L.atLow j) else 0 := by
    by_cases h : radius G i = a <;> simp [h]
  simp only [Ledger.eval,mixedLine,sides,sum_const_zero,add_zero]
  rw [sum_congr rfl n,sum_congr rfl e,sum_sub_distrib,sum_neg_distrib,← mul_sum,layerSum,layerSum]
  linarith only [v]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
