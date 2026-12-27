module
public import LeapsInBounds.Proofs.BookRamsey915.Blue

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

def mm (i j : V) : ℤ :=
  if kind G i = mid ∧ kind G j = mid ∧ G.A i j = 0 ∧ G.E i j = 1 then 1 else 0

namespace Label
variable {G} (L : Label G finalShape)

include L in
lemma unitBlue {v w : V} (p : Pair G v w) (d : G.E v w = 2) (R : G.redMass = 124)
    (i : V) (a : i ∈ layer G 1) : blue G i v = 0 := by
  have e := (L.lastBlue p d R).1
  have h := L.lightBound p
  have t := L.redExternal v
  simp only [L.noLow v p.first,mul_zero,sum_const_zero,sub_zero] at t
  rw [sumLayers G L.roster.loss] at t
  have a0 : (∑ j ∈ layer G 0, G.A v j*G.E v j) = 0 := sum_eq_zero fun j hj => by
    rw [G.E_symm v j,vanish G hj v,mul_zero]
  have a2 : (∑ j ∈ layer G 2, G.A v j*G.E v j) = 0 := sum_eq_zero fun j hj => by
    rw [L.topMid p.first j hj,zero_mul]
  have a3 : (∑ j ∈ layer G 3, G.A v j*G.E v j) = 0 := sum_eq_zero fun j hj => by
    rw [L.topTop p.first j hj,zero_mul]
  have z : ∑ j ∈ layer G 1, blue G v j = 0 := by
    unfold blue
    rw [sum_sub_distrib]
    have n : 0 ≤ ∑ j ∈ layer G 1, blue G v j := sum_nonneg fun j _ => blueNN G v j
    simp only [blue,sum_sub_distrib] at n
    unfold light at h
    omega
  rw [blueSym]
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => blueNN G v j)).mp z i a

include L in
lemma paidRed {v w : V} (p : Pair G v w) (d : G.E v w = 2) (R : G.redMass = 124)
    (i : V) (a : i ∈ layer G 1 ∨ G.low i = 1) : G.red i = G.w i := by
  have z : i ∉ layer G 3 := by
    intro x
    have := layerW G x
    have := normal G (layerNorm G x)
    rcases a with h|h
    · have := layerW G h; omega
    omega
  have n (j : V) (e : j ∈ layer G 3) : blue G i j = 0 := by
    rcases a with h|h
    · rcases p.only j e with rfl|rfl
      · exact L.unitBlue p d R i h
      · exact L.unitBlue p.swap ((G.E_symm _ _).trans d) R i h
    have m := L.roster.triple.part i j h
    rw [(L.topRow j e).1] at m
    have := G.E_nonneg i j
    simp [blue,show G.E i j = 0 by omega]
  have c := otherRow G i z
  rw [sum_eq_zero n] at c
  have b := twoBlue G i
  rw [(L.lastBlue p d R).2.2] at b
  have m : 0 ≤ ∑ j, other G i j := sum_nonneg fun j _ => otherNN G i j
  have := G.color (by decide) i
  have := twiceR G i
  omega

include L in
lemma otherMiddle {v w : V} (p : Pair G v w) (d : G.E v w = 2) (R : G.redMass = 124)
    (i j : V) (h : 0 < other G i j) : kind G i = mid := by
  have u : 0 < blue G i j := by unfold other at h; split at h <;> omega
  have b := single_le_sum (f := blue G i) (fun k _ => blueNN G i k) (mem_univ j)
  rw [blueRow] at b
  have e : ¬ (i ∈ layer G 1 ∨ G.low i = 1) := by
    intro x; rw [L.paidRed p d R i x] at b; omega
  have z : i ∉ layer G 3 := by intro x; simp [other,x] at h
  have x : G.low i = 0 := by have := L.roster.triple.bit i; omega
  have y := typeRange G L.roster.loss i x
  have no : (kind G i).r ≠ 0 := by
    intro l
    have c : i ∈ layer G 0 := mem_filter.mpr ⟨mem_univ _,by
      change G.w i / 2 = 0 at l; simp [kind,x,l]⟩
    simp [blue,vanish G c] at u
  simp only [layer,mem_filter,mem_univ,true_and,kind,Kind.mk.injEq,mid] at e z no y ⊢
  omega

include L in
lemma mmOne {v w : V} (p : Pair G v w) (d : G.E v w = 2) (R : G.redMass = 124) :
    (∑ i, ∑ j ∈ J i, mm G i j) = 2 := by
  have e := (L.lastBlue p d R).2.2
  have eq (i j) : mm G i j = other G i j := by
    have n := otherNN G i j
    have a := single_le_sum (f := other G i) (fun k _ => otherNN G i k) (mem_univ j)
    have b := twoBlue G i
    by_cases h : 0 < other G i j
    · have x := L.otherMiddle p d R i j h
      have y := L.otherMiddle p d R j i (by rw [otherSym]; exact h)
      have z : other G i j = 1 := by omega
      rw [z]
      unfold other at z
      split at z
      · contradiction
      rcases G.zero_one i j with u|u <;> simp [blue,u] at z
      simp [mm,x,y,u,z]
    have q : other G i j = 0 := by omega
    unfold mm
    split
    next k =>
      obtain ⟨x,y,u,t⟩ := k
      simp [other,layer,x,y,mid,blue,u,t] at q
    exact q.symm
  rw [← e]
  refine sum_congr rfl fun i _ => ?_
  simp only [eq,sum_erase_eq_sub (mem_univ i)]
  simp [other,blue,Five.zeroE]

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
