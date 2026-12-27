module

public import LeapsInBounds.Proofs.BookRamsey915.Bound

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915

theorem upper49_mathlib :
    ∀ G : SimpleGraph (Fin 49),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 9 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 15 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  upper

end LeapsInBounds.Proofs.BookRamsey915
