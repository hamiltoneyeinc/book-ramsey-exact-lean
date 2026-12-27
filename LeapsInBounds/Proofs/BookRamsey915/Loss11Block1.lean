module
public import LeapsInBounds.Proofs.BookRamsey915.GeneralCost
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin3
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin4
public import LeapsInBounds.Proofs.BookRamsey915.Loss11Margin5

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss11Block1
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

def rejects (n : Counts) : Bool :=
  decide (Loss11General3.gap n < 0) &&
  decide (Loss11General4.gap n < 0) &&
  (decide (Loss11General5.gap n < 0))

theorem reject (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 11) (b : doubles G = 1)
    (n : Counts) (_ : n.Valid 11 1) (rep : Represents G (n.table 11 1))
    (c : n.c = G.cleans.card) (r : rejects n = true) : False := by
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨⟨low,high⟩,mid⟩ := r
  have cap := generalCost G t (by decide) b rep c
  have q : signature G ≤ 20 ∨ 24 ≤ signature G ∨ signature G = 22 := choices G (s := 11)
  rcases q with s|s|s
  · rw [← Loss11General3.exactGap n] at low
    exact (not_lt_of_ge (cap Loss11General3.cert Loss11General3.ok (s := 20)
      (mul_le_mul_of_nonpos_left s (by decide +kernel : Loss11General3.cert.f.sign ≤ 0)))) low
  · rw [← Loss11General4.exactGap n] at high
    exact (not_lt_of_ge (cap Loss11General4.cert Loss11General4.ok (s := 24)
      (mul_le_mul_of_nonneg_left s (by decide +kernel : 0 ≤ Loss11General4.cert.f.sign)))) high
  · rw [← Loss11General5.exactGap n] at mid
    exact (not_lt_of_ge (cap Loss11General5.cert Loss11General5.ok (s := 22)
      (by rw [s]))) mid

end LeapsInBounds.Proofs.BookRamsey915.Loss11Block1
