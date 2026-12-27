module
public import LeapsInBounds.Proofs.BookRamsey915.LocalSquare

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

def fourth (i : V) := (D G*D G*D G*D G) (some i) (some i)

lemma fourth_eq (i : V) : fourth G i = ∑ j : I, (D G*D G) (some i) j ^ 2 := by
  rw [fourth,Matrix.mul_assoc (D G*D G),Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [Five.symDD G j,sq]

lemma unitRow (i : V) (x : kind G i = ⟨0,1⟩) (j : I) :
    (D G*D G) (some i) j = ∑ k, G.E i k*D G (some k) j := by
  have z : G.low i = 0 := congrArg Kind.x x
  rw [Matrix.mul_apply,Fintype.sum_option,Five.d0,z,zero_mul,zero_add]
  simp [ord,d,z]

lemma unitBit (i : V) (x : kind G i = ⟨0,1⟩) (k : V) : G.E i k = 0 ∨ G.E i k = 1 := by
  have u := capPair G i k
  rw [x] at u
  change G.E i k ≤ 1 at u
  have := G.E_nonneg i k; omega

lemma unitWeight (i : V) (x : kind G i = ⟨0,1⟩) : (∑ k, G.E i k) = 2 := by
  have y := twiceR G i
  rw [x] at y
  exact y.symm

def spread (i : V) (j : I) := ∑ k, G.E i k * D G (some k) j ^ 2

lemma spread_sum (i : V) :
    ∑ j, spread G i j = ∑ k, G.E i k*(D G*D G) (some k) (some k) := by
  unfold spread
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,Matrix.mul_apply]
  congr 1
  exact sum_congr rfl fun j _ => by rw [(G.border_symm j (some k)).2,sq]

lemma spreadLower (i : V) (x : kind G i = ⟨0,1⟩) (j : I) :
    spread G i j + (if some i = j then 2 else 0) ≤ (D G*D G) (some i) j ^ 2 := by
  rw [unitRow G i x]
  split
  next v =>
    subst j
    have e (k) : G.E i k*D G (some k) (some i) = G.E i k ∧
        G.E i k*D G (some k) (some i)^2 = G.E i k := by
      by_cases h : k = i
      · subst k; simp [Five.zeroE]
      rcases unitBit G i x k with u|u <;> simp [ord,h,G.E_symm k i,u]
    simp only [spread,fun k => (e k).1,fun k => (e k).2,unitWeight G i x]; decide
  rw [add_zero]
  have z (k) : 0 ≤ G.E i k*D G (some k) j := by
    have e : (0:ℤ) ≤ D G (some k) j := by
      have l := Top.nonneg G (some k) j
      change 0 ≤ (D G (some k) j:ℝ) at l
      exact_mod_cast l
    exact mul_nonneg (G.E_nonneg _ _) e
  refine le_trans (le_of_eq ?_) (squareMass univ _ z)
  exact sum_congr rfl fun k _ => by rcases unitBit G i x k with u|u <;> simp [u]

lemma spreadUpper (i : V) (x : kind G i = ⟨0,1⟩) (j : I) :
    (D G*D G) (some i) j ^ 2 ≤ 2*spread G i j := by
  let a := (D G*D G) (some i) j
  have h (k) (_ : k ∈ univ) :
      0 ≤ 4*(G.E i k*D G (some k) j^2) - 4*a*(G.E i k*D G (some k) j) + G.E i k*a^2 := by
    linarith only [mul_nonneg (G.E_nonneg i k) (sq_nonneg (2*D G (some k) j-a))]
  have e := sum_nonneg h
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,unitWeight G i x,
    ← unitRow G i x] at e
  unfold spread
  unfold a at e
  linarith only [e]

theorem fourthBounds (t : G.T 23 = -3) (i : V) (x : kind G i = ⟨0,1⟩) :
    (∑ j, G.E i j*(1+2*(kind G j).r+10*G.low j)) ≤ fourth G i ∧
    fourth G i ≤ ∑ j, 2*G.E i j*upper2 (kind G j) := by
  have l := sum_le_sum (s := univ) fun j _ => spreadLower G i x j
  have u := sum_le_sum (s := univ) fun j _ => spreadUpper G i x j
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),spread_sum,← fourth_eq] at l
  rw [← mul_sum,spread_sum,← fourth_eq] at u
  constructor
  · have z := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (localSquare G t j).1 (G.E_nonneg i j)
    simp only [mul_add,sum_add_distrib,mul_one,unitWeight G i x] at z ⊢
    linarith only [z,l]
  refine u.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (localSquare G t j).2
      (mul_nonneg (by decide) (G.E_nonneg _ _))

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
