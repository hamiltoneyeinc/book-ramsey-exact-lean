module
public import LeapsInBounds.Proofs.BookRamsey915.GeneralCost
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Margin11

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Block1
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

def rejects (n : Counts) : Bool :=
  decide (Loss9General9.gap n < 0) &&
  decide (Loss9General10.gap n < 0) &&
  (decide (Loss9General11.gap n < 0))

theorem reject (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9) (b : doubles G = 1)
    (n : Counts) (v : n.Valid 9 1) (rep : Represents G (n.table 9 1))
    (c : n.c = G.cleans.card) (r : rejects n = true) : False := by
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨low,high⟩,mid⟩ := r
  have cap := generalCost G t (by decide) b rep c
  have q : signature G ≤ 20 ∨ 24 ≤ signature G ∨ signature G = 22 := choices G (s := 11)
  rcases q with s|s|s
  · rw [← Loss9General9.exactGap n v] at low
    exact (not_lt_of_ge (cap Loss9General9.cert Loss9General9.ok (s := 20)
      (mul_le_mul_of_nonpos_left s (by decide +kernel : Loss9General9.cert.f.sign ≤ 0)))) low
  · rw [← Loss9General10.exactGap n v] at high
    exact (not_lt_of_ge (cap Loss9General10.cert Loss9General10.ok (s := 24)
      (mul_le_mul_of_nonneg_left s (by decide +kernel : 0 ≤ Loss9General10.cert.f.sign)))) high
  · rw [← Loss9General11.exactGap n v] at mid
    exact (not_lt_of_ge (cap Loss9General11.cert Loss9General11.ok (s := 22)
      (by rw [s]))) mid

end LeapsInBounds.Proofs.BookRamsey915.Loss9Block1
