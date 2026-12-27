module
public import LeapsInBounds.Proofs.BookRamsey915.GeneralCost
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin0
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin8

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Block0
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

def rejects (n : Counts) : Bool :=
  decide (Loss9General0.gap n < 0) &&
  decide (Loss9General1.gap n < 0) &&
  (decide (Loss9General2.gap n < 0) ||
   decide (Loss9General3.gap n < 0) ||
   decide (Loss9General4.gap n < 0) ||
   decide (Loss9General5.gap n < 0) ||
   decide (Loss9General6.gap n < 0) ||
   decide (Loss9General7.gap n < 0) ||
   decide (Loss9General8.gap n < 0))

theorem reject (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9) (b : doubles G = 0)
    (n : Counts) (v : n.Valid 9 0) (rep : Represents G (n.table 9 0))
    (c : n.c = G.cleans.card) (r : rejects n = true) : False := by
  simp only [rejects,Bool.and_eq_true,Bool.or_eq_true,or_assoc,decide_eq_true_eq] at r
  obtain ⟨⟨low,high⟩,mid⟩ := r
  have cap := generalCost G t (by decide) b rep c
  have q : signature G ≤ 20 ∨ 24 ≤ signature G ∨ signature G = 22 := choices G (s := 11)
  rcases q with s|s|s
  · rw [← Loss9General0.exactGap n v] at low
    exact (not_lt_of_ge (cap Loss9General0.cert Loss9General0.ok (s := 20)
      (mul_le_mul_of_nonpos_left s (by decide +kernel : Loss9General0.cert.f.sign ≤ 0)))) low
  · rw [← Loss9General1.exactGap n v] at high
    exact (not_lt_of_ge (cap Loss9General1.cert Loss9General1.ok (s := 24)
      (mul_le_mul_of_nonneg_left s (by decide +kernel : 0 ≤ Loss9General1.cert.f.sign)))) high
  · rcases mid with m|m|m|m|m|m|m
    · rw [← Loss9General2.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General2.cert Loss9General2.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General3.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General3.cert Loss9General3.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General4.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General4.cert Loss9General4.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General5.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General5.cert Loss9General5.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General6.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General6.cert Loss9General6.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General7.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General7.cert Loss9General7.ok (s := 22)
        (by rw [s]))) m
    · rw [← Loss9General8.exactGap n v] at m
      exact (not_lt_of_ge (cap Loss9General8.cert Loss9General8.ok (s := 22)
        (by rw [s]))) m

end LeapsInBounds.Proofs.BookRamsey915.Loss9Block0
