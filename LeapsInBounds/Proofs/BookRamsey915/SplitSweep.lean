module
public import LeapsInBounds.Proofs.BookRamsey915.Columns

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Columns

/-- Split the outer interval before evaluating independent closed subtrees. -/
theorem split0 {p : ℤ → Bool} (a : p 0 = true) : through 0 p = true := by
  change (p 0 && true) = true
  rw [a]; rfl

theorem split1 {p : ℤ → Bool} (a : through 0 p = true) (b : p 1 = true) :
    through 1 p = true := by
  change (p 1 && through 0 p) = true
  rw [a,b]; rfl

theorem split2 {p : ℤ → Bool} (a : through 1 p = true) (b : p 2 = true) :
    through 2 p = true := by
  change (p 2 && through 1 p) = true
  rw [a,b]; rfl

theorem split3 {p : ℤ → Bool} (a : through 2 p = true) (b : p 3 = true) :
    through 3 p = true := by
  change (p 3 && through 2 p) = true
  rw [a,b]; rfl

theorem split4 {p : ℤ → Bool} (a : through 3 p = true) (b : p 4 = true) :
    through 4 p = true := by
  change (p 4 && through 3 p) = true
  rw [a,b]; rfl

theorem split5 {p : ℤ → Bool} (a : through 4 p = true) (b : p 5 = true) :
    through 5 p = true := by
  change (p 5 && through 4 p) = true
  rw [a,b]; rfl

theorem split6 {p : ℤ → Bool} (a : through 5 p = true) (b : p 6 = true) :
    through 6 p = true := by
  change (p 6 && through 5 p) = true
  rw [a,b]; rfl

theorem split7 {p : ℤ → Bool} (a : through 6 p = true) (b : p 7 = true) :
    through 7 p = true := by
  change (p 7 && through 6 p) = true
  rw [a,b]; rfl

theorem split8 {p : ℤ → Bool} (a : through 7 p = true) (b : p 8 = true) :
    through 8 p = true := by
  change (p 8 && through 7 p) = true
  rw [a,b]; rfl

end LeapsInBounds.Proofs.BookRamsey915.Columns
