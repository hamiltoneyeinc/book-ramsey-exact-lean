module
public import LeapsInBounds.Proofs.BookRamsey915.Shape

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

def normals : Finset V := univ.filter fun v => G.low v = 0

def eight (f : ℤ → ℤ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7

lemma common (i j : V) :
    G.A2 i j = (13-G.low i-G.low j)-(5-G.low i-G.low j)*G.A i j+
      (if i = j then 10+G.low i else 0)-G.E i j := by
  rw [G.A2_eq (2*↑(9:ℕ)+5),G.constants.1,G.constants.2.1,G.constants.2.2.1]
  norm_num [low,sub_eq_add_neg,add_assoc]

lemma normal {v : V} (h : v ∈ normals G) : G.low v = 0 := (mem_filter.mp h).2

namespace Label
variable {G} {s : Shape} (L : Label G s)

def fiber (m : ℤ) := (normals G).filter fun v => L.mask v = m
def number (m : ℤ) : ℤ := (L.fiber m).card

lemma splitSum (f : V → ℤ) :
    ∑ v, f v = (∑ v ∈ normals G, f v) + ∑ j, f (L.atLow j) := by
  rw [← L.sum,normals,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rcases L.roster.triple.bit v with x|x <;> simp [x]

lemma byMask (f : V → ℤ) : ∑ v ∈ normals G, f v =
    eight fun m => ∑ v ∈ L.fiber m, f v := by
  let ms : List ℤ := [0,1,2,3,4,5,6,7]
  have ok (v : V) (_ : v ∈ normals G) : L.mask v ∈ ms.toFinset := by
    have := L.mask_range v
    simp [ms]; omega
  have r := sum_fiberwise_of_maps_to ok f
  rw [List.sum_toFinset _ (by decide : ms.Nodup)] at r
  simpa only [ms,eight,fiber,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    add_assoc] using r.symm

lemma maskTotal (f : ℤ → ℤ) : (∑ v ∈ normals G, f (L.mask v)) =
    eight fun m => L.number m*f m := by
  rw [L.byMask]
  have eq (m : ℤ) : ∑ v ∈ L.fiber m, f (L.mask v) = L.number m*f m := by
    have h (v) (hv : v ∈ L.fiber m) : f (L.mask v) = f m := congrArg f (mem_filter.mp hv).2
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,number]
  simp only [eq]

lemma lowDegree (j : Axis) : (∑ v ∈ normals G, bit (L.mask v) j) = 23-s.H j := by
  have d := G.degree (L.atLow j)
  rw [L.low] at d
  unfold deg at d
  rw [L.splitSum] at d
  have q : ∑ r, G.A (L.atLow j) (L.atLow r) = s.H j-1 := by
    rw [← L.lowQ,L.roster.q,sum3]; rfl
  rw [q] at d
  simp_rw [L.mark,G.symm _ (L.atLow j)]
  omega

lemma distinct {j k : Axis} (ne : j ≠ k) : L.atLow j ≠ L.atLow k := by
  fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl ne
    | exact L.roster.ij
    | exact L.roster.ik
    | exact L.roster.jk
    | exact L.roster.ij.symm
    | exact L.roster.ik.symm
    | exact L.roster.jk.symm

lemma lowCommon (j k : Axis) (ne : j ≠ k) :
    (∑ v ∈ normals G, bit (L.mask v) j*bit (L.mask v) k) =
    11-3*s.A j k-s.E j k-(∑ r, s.A j r*s.A r k) := by
  have a := common G (L.atLow j) (L.atLow k)
  rw [L.low,L.low,L.lowAdj,L.lowEdge,ite_eq_right (L.distinct ne),A2,L.splitSum] at a
  simp only [L.lowAdj] at a
  simp_rw [L.mark,G.symm _ (L.atLow j)]
  omega

lemma weightCount (r : ℤ) : Three.count G 0 (2*r) =
    ∑ v ∈ normals G, if wt (L.mask v) = r then 1 else 0 := by
  rw [← count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have eq : ((normals G).filter fun v => wt (L.mask v) = r) =
      (univ.filter fun v => kind G v = ⟨0,r⟩) := by
    ext v
    by_cases h : G.low v = 0
    · simp [normals,h,L.normalKind v h]
    simp [normals,h,kind]
  rw [eq]; rfl

theorem populations (m : ℤ) (a : 0 ≤ m) (b : m ≤ 7) : L.number m = s.pop m := by
  have i := L.lowDegree 0
  have j := L.lowDegree 1
  have k := L.lowDegree 2
  have x := L.lowCommon 0 1 (by decide)
  have y := L.lowCommon 0 2 (by decide)
  have z := L.lowCommon 1 2 (by decide)
  have u := L.weightCount 0
  have v := L.weightCount 3
  rw [L.maskTotal (fun t => bit t 0)] at i
  rw [L.maskTotal (fun t => bit t 1)] at j
  rw [L.maskTotal (fun t => bit t 2)] at k
  rw [L.maskTotal (fun t => bit t 0*bit t 1)] at x
  rw [L.maskTotal (fun t => bit t 0*bit t 2)] at y
  rw [L.maskTotal (fun t => bit t 1*bit t 2)] at z
  rw [L.maskTotal (fun t => if wt t = 0 then 1 else 0)] at u
  rw [L.maskTotal (fun t => if wt t = 3 then 1 else 0)] at v
  norm_num [eight,wt,bit,Shape.H,Shape.A,Shape.E,sum3,L.census.normal0,L.census.normal6]
    at i j k x y z u v
  unfold Shape.pop Shape.N1 Shape.N2 Shape.N4 Shape.N3 Shape.N5 Shape.N6 Shape.N7
  interval_cases m <;> norm_num <;> omega

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
