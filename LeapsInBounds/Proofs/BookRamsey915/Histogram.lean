module
public import LeapsInBounds.Proofs.BookRamsey915.GraphTotal
public import LeapsInBounds.Proofs.BookRamsey915.Charge

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

/-- A histogram can also describe a profile after eliminating dependent counts. -/
abbrev Histogram := List (Kind × ℤ)

def total (P : Histogram) (f : Kind → ℤ) := (P.map fun a => a.2*f a.1).sum

def Represents (P : Histogram) := ∀ f : Kind → ℤ, total P f = ∑ i, f (kind G i)

def population (i : Kind) : ℤ := (univ.filter fun j => kind G j = i).card

lemma pop_nonneg (i : Kind) : 0 ≤ population G i := Int.natCast_nonneg _

theorem histogram {ks : List Kind} (nd : ks.Nodup)
    (all : ∀ i, allowed (-G.T 23) (doubles G) i → i ∈ ks) :
    Represents G (ks.map fun i => (i,population G i)) := by
  intro f
  have m (i : V) (_ : i ∈ univ) : kind G i ∈ ks.toFinset :=
    List.mem_toFinset.mpr (all _ (legal G i))
  have s := sum_fiberwise_of_maps_to' m f
  simp only [sum_const,nsmul_eq_mul] at s
  rw [List.sum_toFinset _ nd] at s
  simpa only [total,List.map_map,Function.comp_def,population] using s

lemma count_correct {P : Histogram} (h : Represents G P) (k : Kind) :
    total P (fun i => if i = k then 1 else 0) = population G k := by
  rw [h]; simp [population]

def charge (c : Ceilings) (P : Histogram) :=
  total P fun i => 2*c.vtx i + total P (pairCap c i) - pairCap c i i

lemma charge_eq {P : Histogram} (h : Represents G P) (c : Ceilings) :
    charge c P = upperCost G c := by
  rw [charge,h]
  refine sum_congr rfl fun i _ => ?_
  rw [h,sum_erase_eq_sub (mem_univ i)]
  ring

lemma countClean : population G ⟨0,0⟩ = G.cleans.card := by
  have e : (univ.filter fun j => kind G j = ⟨0,0⟩) = G.cleans := by
    ext i
    have := twiceR G i
    simp only [cleans,mem_filter,mem_univ,true_and,kind,Kind.mk.injEq,low] at *
    omega
  rw [population,e]

lemma countThin : population G ⟨1,1⟩ = G.thin.card := by
  have e : (univ.filter fun j => kind G j = ⟨1,1⟩) = G.thin := by
    ext i
    have := twiceR G i
    simp only [thin,mem_filter,mem_univ,true_and,kind,Kind.mk.injEq,low] at *
    omega
  rw [population,e]

lemma countUnits : population G ⟨0,1⟩ = G.units.card := by
  have e : (univ.filter fun j => kind G j = ⟨0,1⟩) = G.units := by
    ext i
    have := twiceR G i
    simp only [units,mem_filter,mem_univ,true_and,kind,Kind.mk.injEq,low] at *
    norm_num at *
    omega
  rw [population,e]

def massSquare (i : Kind) := i.x^2 * (2*i.r)
def normalMass (i : Kind) := if i.x = 0 then i.r else 0
def highMass (i : Kind) := if i.x = 1 then i.r else 0
def cross := (∑ i, G.low i^2*G.w i)-G.internalMass

lemma crossCap (i : V) (x : G.low i = 1) : G.w i - G.loss i ≤ cross G := by
  let f (j k : V) := (G.low j-G.low k)^2*G.E j k
  have nn (j k) : 0 ≤ f j k := mul_nonneg (sq_nonneg _) (G.E_nonneg _ _)
  have size : (∑ j, ∑ k, f j k) = 2*cross G := by
    have e (j k : V) : f j k = G.low j^2*G.E j k + G.low k^2*G.E k j -
        2*(G.low j*(G.E j k*G.low k)) := by unfold f; rw [G.E_symm k j]; ring
    simp only [e,sum_sub_distrib,sum_add_distrib]
    rw [sum_comm (f := fun j k => G.low k^2*G.E k j)]
    simp only [← mul_sum,cross,w,internalMass,loss,mass]
    ring
  have bound : 2*(∑ k, f i k) ≤ ∑ j, ∑ k, f j k := by
    have h (j : V) (_ : j ∈ univ) :
        (if i = j then ∑ k, f i k else 0)+f i j ≤ ∑ k, f j k := by
      by_cases a : i = j
      · subst j; simp [f]
      rw [ite_eq_right a,zero_add,show f i j = f j i by unfold f; rw [G.E_symm j i]; ring]
      exact single_le_sum (fun k _ => nn j k) (mem_univ i)
    simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,two_mul] using sum_le_sum h
  have one : G.w i-G.loss i ≤ ∑ k, f i k := by
    unfold w loss mass
    rw [← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    unfold f
    rcases G.range_low rfl k with v|v|v <;> rw [x,v] <;> linarith [G.E_nonneg i k]
  omega

structure ProfileFacts (P : Histogram) (h b : ℤ) : Prop where
  length : total P (fun _ => 1) = 49
  loss : total P Kind.x = h
  double : total P (fun i => if i.x = 2 then 1 else 0) = b
  mass : 2*total P Kind.r = 3*(49-h-2*b)
  energy : total P (fun i => i.v^2) + (h-6)^2 + 4*(27+9*h+22*b+G.internalMass) =
    65*(9+h+2*b)
  even : G.internalMass%2 = 0
  lower : 0 ≤ G.internalMass
  upper : G.internalMass ≤ total P massSquare
  clean : 1 ≤ population G ⟨0,0⟩ ∧ population G ⟨0,0⟩ ≤ 14 ∧
    3*(h+2*b)+h ≤ 52+2*population G ⟨0,0⟩
  thin : population G ⟨0,0⟩ * (population G ⟨1,1⟩+2) ≤ 65

lemma facts {P : Histogram} (h : Represents G P) (t : -G.T 23 ≤ 11) :
    ProfileFacts G P (-G.T 23) (doubles G) := by
  have q : G.Q 23 = -G.T 23 + 2*doubles G := G.double_count
  constructor
  · rw [h]; simp
  · rw [h]; exact G.low_sum
  · rw [h]
    change (∑ i, if G.low i = 2 then (1:ℤ) else 0) = _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  · rw [h,mul_sum]
    simp only [twiceR]
    have w : (∑ i, G.w i) = 3*(49-G.Q 23) := G.total_mass
    omega
  · rw [h]
    simp only [vv]
    have a := energy G
    rw [Fintype.sum_option,u0,z,q,cubic] at a
    unfold doubles at a ⊢; linarith only [a]
  · obtain ⟨a,e⟩ := G.internal_even; omega
  · exact G.internal_cap.1
  · rw [h]
    simp only [massSquare,twiceR,vx]
    exact G.internal_cap.2
  · rw [countClean]; have := cleansRange G t; omega
  rw [countClean,countThin]
  have a : G.cleans.card*(G.thin.card+2) ≤ 65 := G.clean_thin_bound rfl
  exact_mod_cast a

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
