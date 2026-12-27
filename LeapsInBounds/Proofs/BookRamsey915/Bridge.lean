module

public import LeapsInBounds.Statements.BookRamsey
public import LeapsInBounds.Proofs.BookRamsey915.Graph

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915

open Finset LeapsInBounds.BookRamsey
open scoped Classical

private theorem pageCap {m : ℕ} {G : SimpleGraph (Fin 49)} (avoid : ¬ HasBook G m)
    {i j} (edge : G.Adj i j) :
    (∑ k, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0) ≤ (m : ℤ) - 1 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  by_contra! h
  obtain ⟨s, sub, card⟩ := exists_subset_card_eq
    (show m ≤ #{k | G.Adj i k ∧ G.Adj j k} by omega)
  exact avoid ⟨i, j, edge, s, card, fun _ hk => (mem_filter.mp (sub hk)).2⟩

noncomputable def ofAvoiding (G : SimpleGraph (Fin 49)) (red : ¬ HasBook G 9)
    (blue : ¬ HasBook Gᶜ 15) : BookGraph 49 9 15 where
  A i j := if G.Adj i j then 1 else 0
  symm i j := by rw [G.adj_comm i j]
  loopless i := by simp
  zero_one i j := by split <;> simp
  red_book i j _ h := by
    have edge : G.Adj i j := by simpa using h
    refine le_trans (le_of_eq ?_) (pageCap red edge)
    refine sum_congr rfl fun k _ => ?_
    rw [G.adj_comm k j]
    split_ifs <;> simp_all
  blue_book i j ne h := by
    have edge : Gᶜ.Adj i j := ⟨ne, by simpa using h⟩
    refine le_trans (le_of_eq ?_) (pageCap blue edge)
    refine sum_congr rfl fun k _ => ?_
    simp only [SimpleGraph.compl_adj, G.adj_comm k j, ne_comm (a := k) (b := i),
      ne_comm (a := k) (b := j)]
    simp [and_assoc, and_left_comm]

end LeapsInBounds.Proofs.BookRamsey915
