module
public import LeapsInBounds.Proofs.BookRamsey915.UnitMass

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

def doubleMass (i : Kind) := if i.x = 2 then i.r else 0

lemma double_sum {P : Histogram} (h : Represents G P) :
    2*total P doubleMass = ∑ i ∈ Top.doubles G, G.w i := by
  rw [h,mul_sum,Top.doubles,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [doubleMass,vx]; split <;> simp [twiceR]

lemma lone {P : Histogram} (h : Represents G P) (b : doubles G = 1) :
    outflow G = 2*total P doubleMass := by
  rw [double_sum G h,Top.doubles,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases x : G.low i = 2
  · rw [ite_eq_left x]
    refine sum_congr rfl fun j _ => ?_
    by_cases ne : i = j
    · subst j; simp [outside,Five.zeroE]
    have y : G.low j ≠ 2 := by
      intro q
      have sub : ({i,j} : Finset V) ⊆ Top.doubles G := by
        intro k hk; simp at hk; rcases hk with rfl|rfl <;> simp [Top.doubles,x,q]
      have m := card_le_card sub
      rw [card_pair ne] at m
      unfold doubles at b; omega
    simp [outside,x,y]
  simp [outside,x]

lemma closedDoubles (e : outflow G = 0) (c : V) :
    (∑ i ∈ Top.doubles G, ∑ j, G.A c j * G.E i j) =
    ∑ i ∈ Top.doubles G, G.A c i * G.w i := by
  have v := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => ∑ j, outside G i j)
    fun i _ => sum_nonneg fun j _ => outside_nn G i j).mp e
  have z (i j) (x : G.low i = 2) (y : G.low j ≠ 2) : G.E i j = 0 := by
    have d := (sum_eq_zero_iff_of_nonneg (fun k _ => outside_nn G i k)).mp
      (v i (mem_univ i)) j (mem_univ j)
    simpa [outside,x,y] using d
  have m (i j) : (if G.low i = 2 then G.A c j*G.E i j else 0) =
      (if G.low j = 2 then G.A c j*G.E j i else 0) := by
    split_ifs with x y
    · rw [G.E_symm]
    · simp [z i j x y]
    · simp [z j i ‹G.low j = 2› x]
    · rfl
  simp only [Top.doubles,sum_filter,w,mul_sum]
  have cv (p : Prop) [Decidable p] (f : V → ℤ) :
      (if p then ∑ j, f j else 0) = ∑ j, if p then f j else 0 := by by_cases hp : p <;> simp [hp]
  simp only [cv]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => m _ _

/-- For an isolated block of doubles the clean-neighbourhood equation gives
a subset sum of even weights. A full block of three fives needs weight 18
from weights 14, which is impossible. -/
lemma positive_flow {P : Histogram} (h : Represents G P) (b : doubles G = 3)
    (t : -G.T 23 = 9) (y : total P doubleMass = 12 ∨ total P doubleMass = 15) :
    1 ≤ outflow G := by
  by_contra! a
  have e : outflow G = 0 := by have := outflow_nn G; omega
  obtain ⟨c,x,z⟩ := G.forty_nine_clean rfl
  have r (i) (hi : i ∈ Top.doubles G) :
      2*(∑ j, G.A c j * G.E i j) = G.w i+2-8*G.A c i := by
    have q := G.clean_neighbourhood c x z i
    have l := (mem_filter.mp hi).2
    have u : G.x (2*↑(9:ℕ)+5) i = -2 := by
      change G.low i = 2 at l
      unfold low at l; omega
    rw [u] at q; linarith
  have m := sum_congr rfl r
  rw [← mul_sum,closedDoubles G e c,sum_sub_distrib,sum_add_distrib,← double_sum G h,
    sum_const,nsmul_eq_mul,← mul_sum] at m
  unfold doubles at b
  rcases y with v|v
  · have eq : (∑ i ∈ Top.doubles G, G.A c i*G.w i) =
        2*∑ i ∈ Top.doubles G, G.A c i*(kind G i).r := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [mul_left_comm,twiceR]
    omega
  have full (i) (_ : i ∈ Top.doubles G) : G.w i = 10 := by
    have bound (j) (hj : j ∈ Top.doubles G) : 0 ≤ 10-G.w j := by
      have u := legal G j
      have d := (mem_filter.mp hj).2
      change G.low j = 2 at d
      unfold allowed at u
      rw [vx,ite_eq_left d] at u
      have := twiceR G j; omega
    have zero : ∑ j ∈ Top.doubles G, (10-G.w j) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← double_sum G h]; omega
    have := (sum_eq_zero_iff_of_nonneg bound).mp zero i ‹i ∈ Top.doubles G›
    omega
  have eq : (∑ i ∈ Top.doubles G, G.A c i*G.w i) = (∑ i ∈ Top.doubles G, G.A c i)*10 := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [full i hi]
  omega

def extra (h b y : ℤ) := if b = 1 then 2*y else
  if b = 3 ∧ h = 9 ∧ (y = 12 ∨ y = 15) then 1 else 0

theorem projection {P : Histogram} (rep : Represents G P) :
    let b := doubles G
    let h := -G.T 23
    let c := population G ⟨0,0⟩
    let u := population G ⟨1,1⟩
    let cut := total P massSquare-G.internalMass
    let f := max 0 (2*population G ⟨0,1⟩-total P normalMass-
      (cut-extra h b (total P doubleMass))/2)
    45*f+(if u = 0 then 0 else 145)+61*u ≤ 2*(129*(50-2*min c 13)-
      16*(194-2*h)-4*(3+3*h-2*b)) := by
  have l : extra (-G.T 23) (doubles G) (total P doubleMass) ≤ outflow G := by
    unfold extra
    split
    next t => exact (lone G rep t).ge
    split
    next t => exact positive_flow G rep t.1 t.2.1 t.2.2
    exact outflow_nn G
  have n := hits_lower G rep
  have d : G.Q 23 = -G.T 23 + 2*doubles G := G.double_count
  have p := G.charge_bound
  dsimp only
  rw [countThin,countClean,countUnits]
  split_ifs at * <;> omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
