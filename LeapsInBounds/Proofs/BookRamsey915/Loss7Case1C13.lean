module
public import LeapsInBounds.Proofs.BookRamsey915.SplitSweep
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap38

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C13
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

theorem swept : sweep 1 13 (fun n => decide (Loss7Data38.gap n < 0)) = true := by
  apply Columns.split1; apply Columns.split0
  · apply Columns.split1; apply Columns.split0
    · apply Columns.split5; apply Columns.split4; apply Columns.split3; apply Columns.split2; apply Columns.split1; apply Columns.split0
      all_goals decide +kernel
    · apply Columns.split5; apply Columns.split4; apply Columns.split3; apply Columns.split2; apply Columns.split1; apply Columns.split0
      all_goals decide +kernel
  · apply Columns.split0
    · apply Columns.split5; apply Columns.split4; apply Columns.split3; apply Columns.split2; apply Columns.split1; apply Columns.split0
      all_goals decide +kernel

theorem exclude (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -7)
    (b : doubles G = 1) (s : signature G = 22) (n : Counts) (nc : n.c = 13)
    (v : n.valid 1) (rep : Represents G (n.table 1)) : False := by
  have neg := of_decide_eq_true (sweep_ok v (by rw [nc]; exact swept)
    (p := fun m => decide (Loss7Data38.gap m < 0)))
  have cap (f : Seven.Form) (a : Checked 1 f) :
      0 ≤ charge f.maxima (n.table 1) + offset f 22 := by
    rw [charge_eq G rep,← s]
    exact seven_bound G t (by rw [b]; exact a)
  rw [← Loss7Data38.exactGap n] at neg
  exact (not_lt_of_ge (cap _ Loss7Data38.ok)) neg

end LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C13
