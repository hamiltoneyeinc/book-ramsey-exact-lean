module
public import LeapsInBounds.Proofs.BookRamsey915.ThreeRound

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

lemma squareMass {α : Type} (s : Finset α) (f : α → ℤ) (nn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f i^2 ≤ (∑ i ∈ s, f i)^2 := by
  rw [sq,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => nn j) hi) (nn _)

lemma lowSquare (t : G.T 23 = -3) (i : V) (x : G.low i = 1) :
    (∑ j, G.E i j^2) ≤ 20 := by
  obtain ⟨c,u,w⟩ := G.forty_nine_clean rfl
  have b := G.clean_neighbourhood c u w i
  have l : G.x (2*↑(9:ℕ)+5) i = -1 := by unfold low at x; omega
  rw [l] at b
  let f (j : V) := G.A c j*G.E i j
  let g (j : V) := G.E i j-f j
  have m (j) : 0 ≤ f j ∧ 0 ≤ g j ∧ G.E i j^2 = f j^2+g j^2 := by
    rcases G.zero_one c j with h|h <;> simp [g,f,h,G.E_nonneg]
  have v := squareMass univ f fun j => (m j).1
  have d := squareMass univ g fun j => (m j).2.1
  have z : ∑ j, g j = G.w i-∑ j, f j := sum_sub_distrib (G.E i) f
  rw [z] at d
  change 2*(∑ j, f j) = _ at b
  simp only [fun j => (m j).2.2,sum_add_distrib]
  have y := ((G.three_clean_internal (by decide) t c u w).1 i l).1
  rcases Three.lowTypes G t i x with h|h <;>
    rw [y,h.2] at b <;> norm_num at b <;> rw [h.2] at d <;>
    (have s : (∑ j, f j) = (G.w i+2-6*G.A c i)/2 := by rw [y,h.2]; omega
     rw [h.2,y] at s
     rw [s] at v d
     norm_num at v d
     omega)

def upper2 (i : Kind) := if i.x = 0 then 2*i.r^2 else 30

lemma localSquare (t : G.T 23 = -3) (i : V) :
    2*(kind G i).r+10*G.low i ≤ (D G*D G) (some i) (some i) ∧
    (D G*D G) (some i) (some i) ≤ upper2 (kind G i) := by
  rw [ddDiag,upper2,vx,d]
  have e : G.w i ≤ ∑ j, G.E i j^2 := by
    apply sum_le_sum
    intro j _
    have n := G.E_nonneg i j
    by_cases v : G.E i j = 0
    · simp [v]
    exact by rw [sq]; exact le_mul_of_one_le_right n (by omega)
  rw [twiceR]
  rcases Three.types G t i with ⟨x,_⟩|⟨x,_⟩
  · have m : (∑ j, G.E i j^2) ≤ G.w i*(kind G i).r := by
      unfold w; rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      have p := capPair G i j
      simp only [cap,vx,x,ite_true,add_zero] at p
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by omega) (G.E_nonneg _ _)
    rw [← twiceR] at m
    norm_num [x]
    constructor
    · exact e
    · linarith only [m]
  have y := lowSquare G t i x
  norm_num [x]
  omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
