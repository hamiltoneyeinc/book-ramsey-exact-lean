module

public import LeapsInBounds.Statements.BookRamsey

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.StatementMatch

def statementMatch (m n size : Nat) : Prop :=
  LeapsInBounds.BookRamsey.UpperBound m n size ↔
    ∀ G : SimpleGraph (Fin 49),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 9 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 15 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w)

theorem statement :
    LeapsInBounds.BookRamsey.UpperBound 9 15 49 ↔
    ∀ G : SimpleGraph (Fin 49),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 9 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 49), s.card = 15 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Iff.rfl

end LeapsInBounds.Proofs.BookRamsey915.StatementMatch
