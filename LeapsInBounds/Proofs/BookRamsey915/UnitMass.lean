module
public import LeapsInBounds.Proofs.BookRamsey915.MaxRow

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

open scoped Classical

def down (i j : V) :=
  if G.low j < G.low i then (G.low i-G.low j)^2*G.E i j else 0

def outside (i j : V) :=
  if G.low i = 2 ∧ G.low j ≠ 2 then G.E i j else 0

def outflow := ∑ i, ∑ j, outside G i j

lemma down_nn (i j : V) : 0 ≤ down G i j := by
  unfold down; split
  · exact mul_nonneg (sq_nonneg _) (G.E_nonneg _ _)
  · exact le_rfl

lemma outside_nn (i j : V) : 0 ≤ outside G i j := by
  unfold outside; split
  · exact G.E_nonneg _ _
  · exact le_rfl

lemma outflow_nn : 0 ≤ outflow G :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => outside_nn G i j

lemma down_eq : ∑ i, ∑ j, down G i j = cross G := by
  have e (i j : V) : down G i j + down G j i =
      G.low i^2*G.E i j + G.low j^2*G.E j i - 2*(G.low i*(G.E i j*G.low j)) := by
    unfold down; rw [G.E_symm j i]
    split_ifs with a b <;> first | omega | (rw [show G.low i = G.low j by omega]; ring) | ring
  have s := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => e i j
  simp only [sum_add_distrib,sum_sub_distrib] at s
  rw [sum_comm (f := fun i j => down G j i),
    sum_comm (f := fun i j => G.low j^2*G.E j i)] at s
  simp only [← mul_sum] at s
  unfold cross w internalMass loss mass
  linarith only [s]

lemma unitRow (i : V) :
    (∑ j, if j ∈ G.units then G.E i j else 0) +
      (if i ∈ G.units then 2 else 0) + (∑ j, outside G i j) ≤
    (if i ∈ G.hits then 2 else 0) + (if G.low i = 0 then G.w i else 0) +
      ∑ j, down G i j := by
  by_cases z : G.low i = 0
  · have a : (∑ j, if j ∈ G.units then G.E i j else 0) ≤ G.w i := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      · exact G.E_nonneg _ _
    have d : 0 ≤ ∑ j, down G i j := sum_nonneg fun j _ => down_nn G i j
    have o : (∑ j, outside G i j) = 0 := by simp [outside,z]
    rw [o,ite_eq_left z]
    by_cases h : i ∈ G.units
    · have w := (mem_filter.mp h).2.2
      by_cases m : i ∈ G.hits
      · rw [ite_eq_left h,ite_eq_left m]; omega
      have n : (∑ j, if j ∈ G.units then G.E i j else 0) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        split
        next k =>
          rw [G.E_symm]
          exact by_contra fun e => m (mem_filter.mpr ⟨h,j,k,e⟩)
        · rfl
      rw [n,ite_eq_left h,ite_eq_right m]; omega
    rw [ite_eq_right h]; split <;> omega
  have h : i ∉ G.units := by
    intro m; have x := (mem_filter.mp m).2.1; apply z; simp [low,x]
  rw [ite_eq_right h,ite_eq_right z,add_zero,add_zero,← sum_add_distrib]
  refine le_add_of_nonneg_of_le (by split <;> decide) (sum_le_sum fun j _ => ?_)
  have nn := G.E_nonneg i j
  by_cases k : j ∈ G.units
  · have x : G.low j = 0 := by have y := (mem_filter.mp k).2.1; simp [low,y]
    rcases G.range_low rfl i with v|v|v
    · contradiction
    all_goals norm_num [down,outside,k,x,v]
    omega
  rw [ite_eq_right k,zero_add]
  unfold outside
  split
  next v =>
    rcases G.range_low rfl j with w|w|w <;> norm_num [down,v.1,w] <;> omega
  exact down_nn G i j

theorem hits_lower {P : Histogram} (rep : Represents G P) :
    4*(G.units.card:ℤ)+outflow G ≤
    2*G.hits.card + 2*total P normalMass + (total P massSquare-G.internalMass) := by
  have s := sum_le_sum (s := univ) fun i _ => unitRow G i
  have w : (∑ i, ∑ j, if j ∈ G.units then G.E i j else 0) = 2*(G.units.card:ℤ) := by
    rw [sum_comm]
    simp only [← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    have a (i) (hi : i ∈ G.units) : (∑ j, G.E j i) = 2 := by
      simp_rw [G.E_symm _ i]
      exact (mem_filter.mp hi).2.2
    rw [sum_congr rfl a,sum_const,nsmul_eq_mul,mul_comm]
  have z : 2*total P normalMass = ∑ i, if G.low i = 0 then G.w i else 0 := by
    rw [rep,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [normalMass,vx]; split <;> simp [twiceR]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,w,down_eq] at s
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at s
  rw [z,rep]
  simp only [massSquare,vx,twiceR,← sum_filter]
  unfold cross at s
  unfold outflow
  linarith only [s]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
