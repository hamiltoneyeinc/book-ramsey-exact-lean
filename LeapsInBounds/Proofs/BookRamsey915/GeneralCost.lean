module
public import LeapsInBounds.Proofs.BookRamsey915.RoundCensus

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

theorem generalCost {h b : ℤ} {P : Histogram} {c : ℤ}
    (loss : -G.T 23 = h) (choice : h = 3 ∨ h = 9 ∨ h = 11)
    (dbl : doubles G = b) (rep : Represents G P) (clean : c = G.cleans.card)
    (a : General) (ca : General.Checked h b a) {s : ℤ}
    (dir : a.f.sign*s ≤ a.f.sign*signature G) :
    0 ≤ den*charge a.maxima P + a.adjust c s := by
  rw [← loss,← dbl] at ca
  have g := General.bound G (loss.symm ▸ choice) ca
  rw [charge_eq G rep,clean]
  unfold General.adjust at g ⊢
  norm_num [den] at g ⊢
  linarith only [g,dir]

lemma choices {s : ℤ} : signature G ≤ 2*s-2 ∨ 2*s+2 ≤ signature G ∨ signature G = 2*s := by
  obtain ⟨z,h⟩ := Top.evenSign G
  change signature G = 2*z at h
  omega

lemma double_range : 0 ≤ doubles G ∧ 2*doubles G ≤ -G.T 23 := by
  have h (i) (_ : i ∈ univ) : (if G.low i = 2 then (2:ℤ) else 0) ≤ G.low i := by
    have := G.range_low rfl i; split <;> omega
  have a := sum_le_sum h
  rw [← sum_filter,sum_const,nsmul_eq_mul,G.low_sum] at a
  change doubles G * 2 ≤ -G.T 23 at a
  exact ⟨Int.natCast_nonneg _,by omega⟩

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
