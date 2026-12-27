module
public import LeapsInBounds.Proofs.BookRamsey915.Bridge
public import LeapsInBounds.Proofs.BookRamsey915.Tight
public import LeapsInBounds.Proofs.BookRamsey915.Five
public import LeapsInBounds.Proofs.BookRamsey915.Seven
public import LeapsInBounds.Proofs.BookRamsey915.Nine
public import LeapsInBounds.Proofs.BookRamsey915.Eleven
public import LeapsInBounds.Proofs.BookRamsey915.Thirteen
public import LeapsInBounds.Proofs.BookRamsey915.ThreeLabeled

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915

open BookGraph
open LeapsInBounds.BookRamsey

local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "Graph49" => BookGraph (4 * 9 + 13) 9 (9 + 6)

def Remaining (G : Graph49) : Prop :=
  G.T 23 = -3 ∨ G.T 23 = -9

/-- Constraints available before applying the remaining separating forms. -/
structure Necessary (G : Graph49) : Prop where
  cases : Remaining G
  three : G.T 23 = -3 →
    (∀ i, G.x 23 i = -1 → (G.S 23 i = -1 ∧ G.w i = 4) ∨ (G.S 23 i = -2 ∧ G.w i = 6)) ∧
    76 ≤ G.redMass ∧ G.redMass ≤ 136 ∧ G.redMass % 6 = 4 ∧
    1194000 ≤ 8000*G.redMass + 1982*(G.borderedDeficit * G.borderedDeficit).trace
  profiles : G.T 23 = -3 → ∃ a b c, Three.Census G a b c
  tight : G.T 23 = -3 → Three.count G 0 6 ≤ 2 → ∀ i, 32^2 * (Top.joint G).t i ^ 2 ≤ 298^2
  seven : G.T 23 = -7 → 8 ≤ G.redMass ∧ G.redMass % 6 = 2
  budget : 45*(G.hits.card:ℤ) + (if G.thin.card = 0 then 0 else 145) + 61*G.thin.card ≤
    2 * (129*(50-2*(min (G.cleans.card:ℤ) 13)) - 16*(194+2*G.T 23) -
      4*(3-G.Q 23-4*G.T 23))
  internal : Even G.internalMass ∧ 0 ≤ G.internalMass ∧
    G.internalMass ≤ ∑ i, G.low i^2 * G.w i
  energy : (∑ i, Border.u G i^2) + 4*Border.cubic G = 65*(9+G.Q 23)
  norm : 4*(∑ i, Border.g G i^2) +
    (∑ i, Border.u G i*(G.borderedDeficit.mulVec (Border.u G)) i) = 65*Border.cubic G
  interval : ∀ i, Top.left G ^ 2 ≤ (Top.joint G).t i ^ 2 ∧
    (Top.joint G).t i ^ 2 ≤ 65 + 4*(3-(G.T 23:ℝ))
  signature : ∃ z : ℤ, (∑ a, ∑ j, Top.mass G a j * (Top.sign G j:ℝ)) = 2*(z:ℝ)
  moment : ∀ (i : I) (p q : ℕ),
    (∑ j, Top.mass G i j * ((Top.joint G).t j^p * (Top.joint G).k j^q)) =
      (Top.adj G ^ p * Top.defic G ^ q) i i
  logs : ∀ k, Top.Available G k →
    0 ≤ ∑ i ∈ (Top.joint G).rest, Real.log |Top.factorValue G k i|

theorem reduction (G : Graph49) : Necessary G := by
  obtain ⟨alt,_,three⟩ := G.forty_nine_remaining
  have f : G.T 23 ≠ -5 := G.exclude_five
  have s : G.T 23 ≠ -7 := G.exclude_seven
  have e : G.T 23 ≠ -11 := G.exclude_eleven
  have t : G.T 23 ≠ -13 := G.exclude_thirteen
  refine ⟨by unfold Remaining; omega,?_,Three.census G,Three.tightBound G,G.seven_red,G.charge_bound,
    ⟨G.internal_even,G.internal_cap⟩,Border.energy G,Border.norm G,
    fun i => ⟨Top.leftBound G i,Top.rightBound G i⟩,Top.signedMass G,
    Top.moments G,Top.factorLog G⟩
  intro h
  exact ⟨three (by omega),G.forty_nine_three_red rfl h⟩

theorem upper_of (exclude : ∀ G : Graph49, Necessary G → False) :
    LeapsInBounds.BookRamsey.UpperBound 9 15 49 := by
  intro G
  by_contra! h
  let F := ofAvoiding G h.1 h.2
  exact exclude F (reduction F)

theorem upper : LeapsInBounds.BookRamsey.UpperBound 9 15 49 :=
  upper_of fun G h => h.cases.elim G.exclude_three G.exclude_nine

end LeapsInBounds.Proofs.BookRamsey915
