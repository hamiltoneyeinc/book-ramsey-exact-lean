module
public import LeapsInBounds.Proofs.BookRamsey915.LowTriangle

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

def inside (s : Shape) (j k : Axis) := threeSum fun l => s.E j l*s.A k l

def errorTerm (p : Star) (j : Axis) := p.e j*(p.r-bit p.mask j-1)
def errorCap (p : Star) := threeSum fun j => p.e j*|p.r-bit p.mask j-1|

namespace Label
variable {G} {s : Shape} (L : Label G s)

def viewed (j k : Axis) := G.seen (L.atLow j) (L.atLow k)
def mixed (j k : Axis) := H G (some (L.atLow j)) (some (L.atLow k))

lemma seenSplit (j k : Axis) : L.viewed j k =
    (∑ v ∈ normals G, (L.star v).e j*bit (L.mask v) k)+inside s j k := by
  rw [viewed,seen,act,L.splitSum,inside,three_sum]
  congr 1
  · exact sum_congr rfl fun v _ => by
      rw [L.mark,G.symm v (L.atLow k),G.E_symm (L.atLow j) v,mul_comm]; rfl
  exact sum_congr rfl fun i _ => by rw [L.lowAdj,L.lowEdge,mul_comm]

lemma pairU (j k : Axis) (ne : j ≠ k) : L.mixed j k =
    1+3*(2*s.A j k-1)+3*s.E j k-2*s.H j+2*L.viewed j k := by
  rw [mixed,L.lowU j _ (L.distinct ne),L.low,L.lowAdj,L.lowEdge,viewed]; ring

include L in
lemma fullShape (b : s.b = 3) : s.a = 3 ∧ s.x = 1 ∧ s.y = 1 ∧ s.z = 1 := by
  have t := L.valid
  unfold Shape.valid exceptional Shape.b at t
  unfold Shape.b at b; omega

lemma delta (t : s.a = 3) (j : Axis) :
    (∑ v ∈ normals G, errorTerm (L.star v) j) =
    (∑ k, L.viewed j k)-L.viewed j j-6 := by
  have e (v) : errorTerm (L.star v) j =
      (∑ k, G.A (L.atLow k) v*G.E (L.atLow j) v) -
        G.A (L.atLow j) v*G.E (L.atLow j) v-G.E (L.atLow j) v := by
    rw [errorTerm,Star.r,star]
    simp only [← L.normalQ,L.mark,L.roster.q,sum3]
    rw [G.E_symm v (L.atLow j),G.symm (L.atLow j) v,G.symm (L.atLow 0) v,
      G.symm (L.atLow 1) v,G.symm (L.atLow 2) v]
    change G.E (L.atLow j) v * (G.A v L.i+G.A v L.j+G.A v L.k-G.A v (L.atLow j)-1) =
      G.A v L.i*G.E (L.atLow j) v+G.A v L.j*G.E (L.atLow j) v+
      G.A v L.k*G.E (L.atLow j) v-G.A v (L.atLow j)*G.E (L.atLow j) v-G.E (L.atLow j) v
    ring
  have z (k) : errorTerm (L.star (L.atLow k)) j = 0 := by
    rw [errorTerm,Star.r,star]
    simp only [← L.normalQ,L.mark,L.lowQ,L.lowAdj,L.lowEdge]
    fin_cases j <;> fin_cases k <;> norm_num [Shape.A,Shape.H,Shape.E,t]
  have u := L.splitSum (fun v => errorTerm (L.star v) j)
  simp only [z,sum_const_zero,add_zero] at u
  rw [← u]
  simp only [e,sum_sub_distrib]
  rw [sum_comm]
  have h : G.w (L.atLow j) = 6 := by rw [L.lowWeight,Shape.H,t]; split <;> decide
  rw [← h]
  rfl

lemma absError (j : Axis) :
    |(∑ v ∈ normals G, errorTerm (L.star v) j)| ≤
      ∑ v ∈ normals G, (L.star v).e j*|(L.star v).r-bit (L.mask v) j-1| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun v _ => by
    rw [errorTerm,abs_mul,abs_of_nonneg (show 0 ≤ (L.star v).e j from G.E_nonneg _ _)]; rfl

lemma hh (t : s.a = 3) :
    (sides fun j k => |L.mixed j k-4-3*s.E j k|) ≤
      3*∑ v ∈ normals G, errorCap (L.star v) := by
  have y (i j) : L.viewed i j = L.viewed j i := by
    have e := L.symmetry i j
    simp [Shape.H,t] at e
    exact e
  have p := L.absError 0
  have q := L.absError 1
  have r := L.absError 2
  simp only [L.delta t,sum3,y 1 0,y 2 0,y 2 1] at p q r
  rw [sides,L.pairU _ _ (by decide),L.pairU _ _ (by decide),L.pairU _ _ (by decide)]
  simp only [errorCap,threeSum,sum_add_distrib,show ∀ v, (L.star v).mask = L.mask v from fun _ => rfl]
  norm_num [Shape.H,Shape.A,t]
  simp only [abs_eq_max_neg] at p q r ⊢
  omega

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
