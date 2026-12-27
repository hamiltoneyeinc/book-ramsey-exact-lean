module
public import LeapsInBounds.Proofs.BookRamsey915.SplitSweep
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap13
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap14
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap15
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap16
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap17
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap18
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap19
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Gap20

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C12
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def gap (n : Counts) : ℤ :=
  if n.h1 0 = 3 then Loss7Data13.gap n else
  if n.h1 0 = 2 then Loss7Data14.gap n else
  if n.h1 0 = 1 then Loss7Data15.gap n else
  if n.p 0 = 15 then Loss7Data16.gap n else
  if n.p 0 = 17 then Loss7Data17.gap n else
  if n.p 0 = 19 then Loss7Data18.gap n else
  if n.p 0 = 21 then Loss7Data19.gap n else
  Loss7Data20.gap n

theorem swept : sweep 0 12 (fun n => decide (gap n < 0)) = true := by
  apply Columns.split0
  apply Columns.split0
  apply Columns.split6; apply Columns.split5; apply Columns.split4; apply Columns.split3; apply Columns.split2; apply Columns.split1; apply Columns.split0
  all_goals decide +kernel

theorem exclude (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -7)
    (b : doubles G = 0) (s : signature G = 22) (n : Counts) (nc : n.c = 12)
    (v : n.valid 0) (rep : Represents G (n.table 0)) : False := by
  have neg := of_decide_eq_true (sweep_ok v (by rw [nc]; exact swept)
    (p := fun m => decide (gap m < 0)))
  have cap (f : Seven.Form) (a : Checked 0 f) :
      0 ≤ charge f.maxima (n.table 0) + offset f 22 := by
    rw [charge_eq G rep,← s]
    exact seven_bound G t (by rw [b]; exact a)
  unfold gap at neg
  split_ifs at neg
  · rw [← Loss7Data13.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data13.ok)) neg
  · rw [← Loss7Data14.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data14.ok)) neg
  · rw [← Loss7Data15.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data15.ok)) neg
  · rw [← Loss7Data16.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data16.ok)) neg
  · rw [← Loss7Data17.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data17.ok)) neg
  · rw [← Loss7Data18.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data18.ok)) neg
  · rw [← Loss7Data19.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data19.ok)) neg
  · rw [← Loss7Data20.exactGap n v] at neg
    exact (not_lt_of_ge (cap _ Loss7Data20.ok)) neg

end LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C12
