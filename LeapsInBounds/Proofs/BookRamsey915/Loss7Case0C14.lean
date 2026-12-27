module
public import LeapsInBounds.Proofs.BookRamsey915.SplitSweep
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap29
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap30
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap31
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap32
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap33
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap34
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap35

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C14
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def gap (n : Counts) : ℤ :=
  if n.h1 0 = 2 then Loss7Data29.gap n else
  if n.h1 0 = 1 then Loss7Data30.gap n else
  if n.p 0 = 15 then Loss7Data31.gap n else
  if n.p 0 = 17 then Loss7Data32.gap n else
  if n.p 0 = 19 then Loss7Data33.gap n else
  if n.p 0 = 21 then Loss7Data34.gap n else
  Loss7Data35.gap n

theorem swept : sweep 0 14 (fun n => decide (gap n < 0)) = true := by
  apply Columns.split0
  apply Columns.split0
  apply Columns.split7; apply Columns.split6; apply Columns.split5; apply Columns.split4; apply Columns.split3; apply Columns.split2; apply Columns.split1; apply Columns.split0
  all_goals decide +kernel

theorem exclude (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -7)
    (b : doubles G = 0) (s : signature G = 22) (n : Counts) (nc : n.c = 14)
    (v : n.valid 0) (rep : Represents G (n.table 0)) : False := by
  have neg := of_decide_eq_true (sweep_ok v (by rw [nc]; exact swept)
    (p := fun m => decide (gap m < 0)))
  have cap (f : Seven.Form) (a : Checked 0 f) :
      0 ≤ charge f.maxima (n.table 0) + offset f 22 := by
    rw [charge_eq G rep,← s]
    exact seven_bound G t (by rw [b]; exact a)
  unfold gap at neg
  split_ifs at neg
  · rw [← Loss7Data29.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data29.ok)) neg
  · rw [← Loss7Data30.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data30.ok)) neg
  · rw [← Loss7Data31.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data31.ok)) neg
  · rw [← Loss7Data32.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data32.ok)) neg
  · rw [← Loss7Data33.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data33.ok)) neg
  · rw [← Loss7Data34.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data34.ok)) neg
  · rw [← Loss7Data35.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data35.ok)) neg

end LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C14
