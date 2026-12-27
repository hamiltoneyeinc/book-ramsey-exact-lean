module
public import LeapsInBounds.Proofs.BookRamsey915.LocalMoments

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Three

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def pop (x w : ℤ) := univ.filter fun i => G.low i = x ∧ G.w i = w
def count (x w : ℤ) : ℤ := (pop G x w).card
def p := ∑ i, G.low i * G.q i

lemma lowTypes (t : G.T 23 = -3) (i : V) (x : G.low i = 1) :
    (G.q i = 1 ∧ G.w i = 4) ∨ (G.q i = 2 ∧ G.w i = 6) := by
  have a := G.three_no_isolated rfl t i (by unfold low at x; omega)
  have := G.count_eq i
  omega

lemma types (t : G.T 23 = -3) (i : V) :
    (G.low i = 0 ∧ (G.w i = 0 ∨ G.w i = 2 ∨ G.w i = 4 ∨ G.w i = 6)) ∨
    (G.low i = 1 ∧ ((G.q i = 1 ∧ G.w i = 4) ∨ (G.q i = 2 ∧ G.w i = 6))) := by
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  rcases H.bit i with x|x
  · have := H.count i
    have := H.wt i
    omega
  exact Or.inr ⟨x,lowTypes G t i x⟩

lemma evenP : Even (p G) := by
  let f := fun i j => G.low i*(G.A i j * G.low j)
  let a := fun i j => if i < j then f i j else 0
  have e (i j) : f i j = a i j + a j i := by
    unfold a f
    rcases lt_trichotomy i j with x|x|x
    · simp [x,not_lt.mpr x.le]
    · subst j; simp [G.loopless]
    simp only [x,ite_true,not_lt.mpr x.le,ite_false,zero_add,G.symm j i]
    ring
  have eq : p G = ∑ i, ∑ j, f i j := by simp only [p,q,act,f,mul_sum]
  rw [eq]
  simp only [e,sum_add_distrib]
  rw [sum_comm (f := fun i j => a j i)]
  exact Even.add_self _

def admissible (a b c : ℤ) : Prop :=
  (a = 2 ∨ a = 3) ∧ 0 ≤ b ∧ b ≤ a ∧ 1 ≤ c ∧ c ≤ 16-3*a-b ∧ (a = 2 → b = 0 → 2 ≤ c)

def profiles : Finset (ℕ × ℕ × ℕ) :=
  ((range 4) ×ˢ (range 4) ×ˢ (range 11)).filter fun (a,b,c) =>
    (a = 2 ∨ a = 3) ∧ b ≤ a ∧ 1 ≤ c ∧ c+3*a+b ≤ 16 ∧ (a = 2 → b = 0 → 2 ≤ c)

lemma number : profiles.card = 48 := by decide +kernel

structure Census (a b c : ℤ) : Prop where
  valid : admissible a b c
  included : (a.toNat,b.toNat,c.toNat) ∈ profiles
  internal : G.internalMass = 2*b
  degree : p G = 2*a
  low4 : count G 1 4 = 6-2*a
  low6 : count G 1 6 = 2*a-3
  normal0 : count G 0 0 = c
  normal6 : count G 0 6 = 16-3*a-b-c
  normal4 : count G 0 4 = 20-2*a+c-2*count G 0 6
  normal2 : count G 0 2 = 46-c-count G 0 4-count G 0 6

private def indicator (x w : ℤ) (i : V) : ℤ :=
  if G.low i = x ∧ G.w i = w then 1 else 0

private lemma total (x w : ℤ) : ∑ i, indicator G x w i = count G x w := by
  simp [indicator,count,pop]

lemma census (t : G.T 23 = -3) : ∃ a b c, Census G a b c := by
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  have sq : G.Q 23 = 3 := by
    rw [← G.sumSq,← H.total]
    exact sum_congr rfl fun i _ => by rcases H.bit i with e|e <;> rw [e] <;> decide
  have no : (Top.doubles G).card = 0 := by have := G.double_count; omega
  have bound : G.internalMass ≤ p G := by
    apply sum_le_sum
    intro i _
    rcases H.bit i with h|h
    · simp [h]
    simpa [h] using H.internal i h
  have tW : ∑ i, G.w i = 138 := by
    have b := G.total_mass
    norm_num [sq] at b; exact b
  have tU : ∑ i, Border.u G (some i)^2 = 555 - 4*G.internalMass := by
    have e := Border.energy G
    rw [Fintype.sum_option,Border.u0,Border.z,Border.cubic,t,no,sq] at e
    norm_num at e; omega
  have each (i : V) (_ : i ∈ univ) :
      1 = indicator G 0 0 i + indicator G 0 2 i + indicator G 0 4 i + indicator G 0 6 i + G.low i ∧
      G.low i = indicator G 1 4 i + indicator G 1 6 i ∧
      G.low i * G.q i = indicator G 1 4 i + 2*indicator G 1 6 i ∧
      G.w i = 2*indicator G 0 2 i + 4*indicator G 0 4 i + 6*indicator G 0 6 i +
        4*indicator G 1 4 i + 6*indicator G 1 6 i ∧
      Border.u G (some i)^2 =
        4*indicator G 0 2 i + 16*indicator G 0 4 i + 36*indicator G 0 6 i +
        25*indicator G 1 4 i + 49*indicator G 1 6 i := by
    rw [Border.uOrd]
    unfold indicator
    rcases types G t i with ⟨x,a|a|a|a⟩|⟨x,⟨l,a⟩|⟨l,a⟩⟩ <;> norm_num [x,a] <;> omega
  have e1 := sum_congr (s₁ := univ) rfl fun i hi => (each i hi).1
  have e2 := sum_congr (s₁ := univ) rfl fun i hi => (each i hi).2.1
  have e3 := sum_congr (s₁ := univ) rfl fun i hi => (each i hi).2.2.1
  have e4 := sum_congr (s₁ := univ) rfl fun i hi => (each i hi).2.2.2.1
  have e5 := sum_congr (s₁ := univ) rfl fun i hi => (each i hi).2.2.2.2
  simp only [sum_add_distrib,← mul_sum,total,H.total,tW,tU,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at e1 e2 e3 e4 e5
  norm_num at e1
  change p G = _ at e3
  have nn (x w) : 0 ≤ count G x w := by unfold count; omega
  have pos : 1 ≤ count G 0 0 := by
    obtain ⟨i,x,w⟩ := H.clean
    have e : 0 < (pop G 0 0).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by unfold low; omega⟩⟩
    unfold count; omega
  obtain ⟨a,ha⟩ := evenP G
  obtain ⟨b,hb⟩ := G.internal_even
  have hi := G.internal_cap.1
  have := nn 1 4
  have := nn 1 6
  have := nn 0 4
  have := nn 0 6
  refine ⟨a,b,count G 0 0,?_,?_,by omega,by omega,by omega,by omega,rfl,
    by omega,by omega,by omega⟩
  · unfold admissible; omega
  simp only [profiles,mem_filter,mem_product,mem_range]
  omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Three
