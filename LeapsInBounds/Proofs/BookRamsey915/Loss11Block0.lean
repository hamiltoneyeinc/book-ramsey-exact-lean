module
public import LeapsInBounds.Proofs.BookRamsey915.GeneralCost
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin0
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin1
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin2

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss11Block0
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

def rejects (n : Counts) : Bool :=
  decide (Loss11General0.gap n < 0) &&
  decide (Loss11General1.gap n < 0) &&
  (decide (Loss11General2.gap n < 0))

theorem reject (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 11) (b : doubles G = 0)
    (n : Counts) (v : n.Valid 11 0) (rep : Represents G (n.table 11 0))
    (c : n.c = G.cleans.card) (r : rejects n = true) : False := by
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨low,high⟩,mid⟩ := r
  have cap := generalCost G t (by decide) b rep c
  have q : signature G ≤ 20 ∨ 24 ≤ signature G ∨ signature G = 22 := choices G (s := 11)
  rcases q with s|s|s
  · rw [← Loss11General0.exactGap n v] at low
    exact (not_lt_of_ge (cap Loss11General0.cert Loss11General0.ok (s := 20)
      (mul_le_mul_of_nonpos_left s (by decide +kernel : Loss11General0.cert.f.sign ≤ 0)))) low
  · rw [← Loss11General1.exactGap n v] at high
    exact (not_lt_of_ge (cap Loss11General1.cert Loss11General1.ok (s := 24)
      (mul_le_mul_of_nonneg_left s (by decide +kernel : 0 ≤ Loss11General1.cert.f.sign)))) high
  · rw [← Loss11General2.exactGap n v] at mid
    exact (not_lt_of_ge (cap Loss11General2.cert Loss11General2.ok (s := 22)
      (by rw [s]))) mid

end LeapsInBounds.Proofs.BookRamsey915.Loss11Block0
