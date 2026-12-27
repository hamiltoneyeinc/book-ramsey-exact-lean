module
public import LeapsInBounds.Proofs.BookRamsey915.Branch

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

def prod3 (i j k : V) := G.E i j*G.E i k*G.E j k

lemma cyclic (i j k : V) : prod3 G i j k = prod3 G j k i := by
  unfold prod3; rw [G.E_symm j i,G.E_symm k i]; ring

lemma swap3 (i j k : V) : prod3 G i j k = prod3 G i k j := by
  unfold prod3; rw [G.E_symm k j]; ring

lemma cycleSum (f : V → V → V → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f j k i := by
  rw [sum_comm (f := fun i j => ∑ k, f j k i)]
  exact sum_congr rfl fun _ _ => sum_comm

def triCost (d : ℤ) (i : Kind) :=
  if i.x = 1 then (if d < 0 then (2:ℤ) else 0)
  else if i.r = 3 then -1 else if i.r = 0 then 0 else 2

namespace Branch
variable {G} {s : Shape} {d : ℤ} (L : Branch G s d)

include L in
lemma cycleRange (i j : V) (x : G.E i j ≠ 0) :
    triCost d (kind G i) = -1 ∧ i ∈ layer G 3 ∨ triCost d (kind G i) = 2 ∨
    triCost d (kind G i) = 0 ∧ j ∉ layer G 3 := by
  rcases L.roster.triple.bit i with h|h
  · have u : (kind G i).r ≠ 0 := by
      intro q
      have n : i ∈ layer G 0 := mem_filter.mpr ⟨mem_univ _,by
        change G.w i/2 = 0 at q; simp [kind,h,q]⟩
      exact x (vanish G n j)
    by_cases q : (kind G i).r = 3
    · exact Or.inl ⟨by simp [triCost,vx,h,q],mem_filter.mpr ⟨mem_univ _,by
        change G.w i/2 = 3 at q; simp [kind,h,q]⟩⟩
    exact Or.inr (Or.inl (by simp [triCost,vx,h,u,q]))
  by_cases q : d < 0
  · exact Or.inr (Or.inl (by simp [triCost,vx,h,q]))
  refine Or.inr (Or.inr ⟨by simp [triCost,vx,h,q],?_⟩)
  intro a
  have f := L.isFinal (by omega)
  subst s
  have u := L.roster.triple.part i j h
  rw [(L.toLabel.topRow j a).1] at u
  exact x (le_antisymm u (G.E_nonneg _ _))

include L in
lemma cycleWeight (two : s.N7 ≤ 2) (i j k : V) :
    0 ≤ (triCost d (kind G i)+triCost d (kind G j)+triCost d (kind G k))*prod3 G i j k := by
  by_cases h : prod3 G i j k = 0
  · simp [h]
  have z : G.E i j ≠ 0 ∧ G.E i k ≠ 0 ∧ G.E j k ≠ 0 := by
    unfold prod3 at h; simp only [mul_eq_zero,not_or] at h; tauto
  have three : ¬ (i ∈ layer G 3 ∧ j ∈ layer G 3 ∧ k ∈ layer G 3) := by
    rintro ⟨a,b,c⟩
    have le := card_le_card (show ({i,j,k} : Finset V) ⊆ layer G 3 from by
      intro v m; simp at m; rcases m with rfl|rfl|rfl <;> assumption)
    have ne (v w : V) (x : G.E v w ≠ 0) : v ≠ w := fun e => x (by rw [e,Five.zeroE])
    rw [card_insert_of_notMem (by simp [ne i j z.1,ne i k z.2.1]),card_pair (ne j k z.2.2)] at le
    have q : ((layer G 3).card:ℤ) = s.N7 := (layerSize G 3).trans L.census.normal6
    omega
  have a := L.cycleRange i j z.1
  have b := L.cycleRange j k z.2.2
  have c := L.cycleRange k i (by rw [G.E_symm]; exact z.2.1)
  have x := L.cycleRange i k z.2.1
  have y := L.cycleRange j i (by rw [G.E_symm]; exact z.1)
  have w := L.cycleRange k j (by rw [G.E_symm]; exact z.2.2)
  refine mul_nonneg ?_ (mul_nonneg (mul_nonneg (G.E_nonneg i j) (G.E_nonneg i k)) (G.E_nonneg j k))
  by_cases i0 : i ∈ layer G 3 <;> by_cases j0 : j ∈ layer G 3 <;> by_cases k0 : k ∈ layer G 3 <;>
    simp [i0,j0,k0] at a b c x y w three <;> omega

include L in
theorem triangleBound (two : s.N7 ≤ 2) :
    0 ≤ ∑ i, triCost d (kind G i)*triangle G i := by
  let f (i j k : V) := triCost d (kind G i)*prod3 G i j k
  have m (i j k) : 0 ≤ f i j k+f j k i+f k i j := by
    have e := L.cycleWeight two i j k
    unfold f
    rw [← cyclic G i j k,cyclic G k i j,← add_mul,← add_mul]
    exact e
  have r := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => sum_nonneg (s := univ) fun k _ => m i j k
  simp only [sum_add_distrib] at r
  rw [← cycleSum (fun i j k => f j k i),← cycleSum f] at r
  simp only [f,← mul_sum,prod3] at r
  unfold triangle
  omega

end Branch
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
