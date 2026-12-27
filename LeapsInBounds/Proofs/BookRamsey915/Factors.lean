module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import LeapsInBounds.Proofs.BookRamsey915.Conjugates

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix BasisData
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Polynomial

def factor : ℕ → ℤ[X]
  | 0 => 4-X^2-7*X
  | 7 => X
  | 8 => 2*X-1
  | 9 => X-1
  | 23 => 3*X-1
  | 25 => 3*X-2
  | 30 => C 14*X^2 + C (-14)*X + C (3)
  | 31 => C 1*X^2 + C (5)*X + C (-4)
  | 32 => C 5*X^2 + C (-5)*X + C (1)
  | 33 => C 2*X^2 + C (0)*X + C (-1)
  | 34 => C 1*X^2 + C (1)*X + C (-1)
  | 35 => C 11*X^2 + C (-12)*X + C (3)
  | 36 => C 1*X^2 + C (6)*X + C (-2)
  | 37 => C 1*X^2 + C (-3)*X + C (1)
  | _ => 1

def factorValue (k : ℕ) (i : I) :=
  ((factor k).map (Int.castRingHom ℝ)).eval ((joint G).root i)

private lemma inBand (t : G.T 23 = -3) (i : I) :
    34 ≤ (joint G).t i^2 ∧ (joint G).t i^2 ≤ 89 := by
  have a := leftBound G i
  have b := rightBound G i
  norm_num [left,t] at a b
  constructor <;> linarith only [a,b]

lemma repT : (joint G).represents (joint G).t := ⟨G.borderedAdjacency,(joint G).tu⟩
lemma repK : (joint G).represents (joint G).k := ⟨G.borderedDeficit,(joint G).ku⟩

private lemma basic (k : ℕ) (e : k = 0 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 23 ∨ k = 25)
    (i : I) (hi : i ∈ (joint G).rest) : factorValue G k i ≠ 0 := by
  have it := (joint G).integralValue (repT G) i
  have ik := (joint G).integralValue (repK G) i
  simp only [rest,mem_filter,mem_univ,true_and] at hi
  intro h
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [factorValue,factor,root] at h
  · exact hi.1 (by linarith only [h,(joint G).value i])
  · exact hi.2.1 (by linarith only [h])
  · apply notRatio ik 4 1 (by decide) (by decide)
    push_cast
    have a : (joint G).t i = 8 := by linarith only [h]
    have z := (joint G).value i
    rw [a] at z
    linarith only [z]
  · exact hi.2.2 (by linarith only [h])
  · apply notRatio it 3 23 (by decide) (by decide)
    push_cast; linarith only [h]
  apply notRatio it 3 25 (by decide) (by decide)
  push_cast; linarith only [h]

set_option maxHeartbeats 6000000 in
private lemma extraFactor (t : G.T 23 = -3) (k : ℕ) (l : 30 ≤ k) (u : k ≤ 37)
    (i : I) : factorValue G k i ≠ 0 := by
  have ht := repT G
  have intT := (joint G).integralValue ht
  have intK := (joint G).integralValue (repK G)
  intro h
  interval_cases k <;> simp only [factorValue,factor,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,eval_add,eval_mul,eval_pow,
    eval_C,eval_X,Int.coe_castRingHom] at h
  · have eq : (14:ℝ)*(joint G).root i ^ 2 + (-14)*(joint G).root i + (3) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 14 (-14) (3) 5
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    apply notRatio ((intK i).add (intK j)) 7 3 (by decide) (by decide)
    push_cast
    nlinarith only [congrArg (· ^ 2) s,p,(joint G).value i,(joint G).value j]
  · have eq : (1:ℝ)*(joint G).root i ^ 2 + (5)*(joint G).root i + (-4) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 1 (5) (-4) 6
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    have left := inBand G t i
    have right := inBand G t j
    nlinarith only [s,p,left.1,left.2,right.1,right.2,
      congrArg (· ^ 2) s,congrArg (· * (joint G).t i) s,congrArg (· * (joint G).t j) s]
  · have eq : (5:ℝ)*(joint G).root i ^ 2 + (-5)*(joint G).root i + (1) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 5 (-5) (1) 2
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    apply notRatio ((intK i).add (intK j)) 5 2 (by decide) (by decide)
    push_cast
    nlinarith only [congrArg (· ^ 2) s,p,(joint G).value i,(joint G).value j]
  · have eq : (2:ℝ)*(joint G).root i ^ 2 + (0)*(joint G).root i + (-1) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 2 (0) (-1) 2
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    apply notRatio ((intK i).mul (intK j)) 4 (-49) (by decide) (by decide)
    push_cast
    have u := (joint G).value i
    have v := (joint G).value j
    have w : (joint G).t i + (joint G).t j = 14 := by linarith only [s]
    have z : (joint G).t i * (joint G).t j = 47 := by linarith only [p]
    nlinarith only [congrArg (· ^ 2) w,z,congrArg (· ^ 2) z,congrArg₂ (· * ·) u v]
  · have eq : (1:ℝ)*(joint G).root i ^ 2 + (1)*(joint G).root i + (-1) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 1 (1) (-1) 2
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    have left := inBand G t i
    have right := inBand G t j
    nlinarith only [s,p,left.1,left.2,right.1,right.2,
      congrArg (· ^ 2) s,congrArg (· * (joint G).t i) s,congrArg (· * (joint G).t j) s]
  · have eq : (11:ℝ)*(joint G).root i ^ 2 + (-12)*(joint G).root i + (3) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 11 (-12) (3) 3
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    apply notRatio ((intT i).add (intT j)) 11 178 (by decide) (by decide)
    push_cast; linarith only [s]
  · have eq : (1:ℝ)*(joint G).root i ^ 2 + (6)*(joint G).root i + (-2) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 1 (6) (-2) 6
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    have left := inBand G t i
    have right := inBand G t j
    nlinarith only [s,p,left.1,left.2,right.1,right.2,
      congrArg (· ^ 2) s,congrArg (· * (joint G).t i) s,congrArg (· * (joint G).t j) s]
  · have eq : (1:ℝ)*(joint G).root i ^ 2 + (-3)*(joint G).root i + (1) = 0 := by
      push_cast at h
      linarith only [h]
    obtain ⟨j,s,p⟩ := (joint G).pairAtRoot ht i 1 (-3) (1) 2
      (by decide) (by decide) (by push_cast; exact eq)
    norm_num at s p
    have left := inBand G t i
    have right := inBand G t j
    nlinarith only [s,p,left.1,left.2,right.1,right.2,
      congrArg (· ^ 2) s,congrArg (· * (joint G).t i) s,congrArg (· * (joint G).t j) s]

def Available (k : ℕ) := (k = 0 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 23 ∨ k = 25) ∨
    G.T 23 = -3 ∧ 30 ≤ k ∧ k ≤ 37

theorem factorNZ (k : ℕ) (e : Available G k) (i : I) (hi : i ∈ (joint G).rest) :
    factorValue G k i ≠ 0 := by
  rcases e with h|⟨t,l,u⟩
  · exact basic G k h i hi
  exact extraFactor G t k l u i

theorem factorLog (k : ℕ) (e : Available G k) :
    0 ≤ ∑ i ∈ (joint G).rest, Real.log |factorValue G k i| := by
  have p := Real.log_nonneg (algebraicNorm G (factor k) (factorNZ G k e))
  rw [← Real.log_prod (fun i hi => abs_ne_zero.mpr (factorNZ G k e i hi))]
  exact p

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
