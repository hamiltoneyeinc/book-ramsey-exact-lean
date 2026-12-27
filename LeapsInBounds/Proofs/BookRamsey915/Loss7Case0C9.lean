module
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap10

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C9
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem swept : sweep 0 9 (fun n => decide (Loss7Data10.gap n < 0)) = true := by
  decide +kernel

theorem exclude (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -7)
    (b : doubles G = 0) (s : signature G = 22) (n : Counts) (nc : n.c = 9)
    (v : n.valid 0) (rep : Represents G (n.table 0)) : False := by
  have neg := of_decide_eq_true (sweep_ok v (by rw [nc]; exact swept)
    (p := fun m => decide (Loss7Data10.gap m < 0)))
  have cap (f : Seven.Form) (a : Checked 0 f) :
      0 ≤ charge f.maxima (n.table 0) + offset f 22 := by
    rw [charge_eq G rep,← s]
    exact seven_bound G t (by rw [b]; exact a)
  rw [← Loss7Data10.exactGap n v] at neg
  exact (not_lt_of_ge (cap _ Loss7Data10.ok)) neg

end LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C9
