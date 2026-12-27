module
public import LeapsInBounds.Proofs.BookRamsey915.ThreeRound
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General0
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General1
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General2
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General3
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General4
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General5
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General6
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General7
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General8
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General9
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General10
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General11
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General12
public import LeapsInBounds.Proofs.BookRamsey915.Loss3General13

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

open Three

def gap0 (a b c : ℤ) := den*charge Loss3General0.cert.maxima (table a b c) +
  Loss3General0.cert.adjust c 22
def gap1 (a b c : ℤ) := den*charge Loss3General1.cert.maxima (table a b c) +
  Loss3General1.cert.adjust c 26
def gap2 (a b c : ℤ) := den*charge Loss3General2.cert.maxima (table a b c) +
  Loss3General2.cert.adjust c 24
def gap3 (a b c : ℤ) := den*charge Loss3General3.cert.maxima (table a b c) +
  Loss3General3.cert.adjust c 24
def gap4 (a b c : ℤ) := den*charge Loss3General4.cert.maxima (table a b c) +
  Loss3General4.cert.adjust c 24
def gap5 (a b c : ℤ) := den*charge Loss3General5.cert.maxima (table a b c) +
  Loss3General5.cert.adjust c 24
def gap6 (a b c : ℤ) := den*charge Loss3General6.cert.maxima (table a b c) +
  Loss3General6.cert.adjust c 24
def gap7 (a b c : ℤ) := den*charge Loss3General7.cert.maxima (table a b c) +
  Loss3General7.cert.adjust c 24
def gap8 (a b c : ℤ) := den*charge Loss3General8.cert.maxima (table a b c) +
  Loss3General8.cert.adjust c 24
def gap9 (a b c : ℤ) := den*charge Loss3General9.cert.maxima (table a b c) +
  Loss3General9.cert.adjust c 24
def gap10 (a b c : ℤ) := den*charge Loss3General10.cert.maxima (table a b c) +
  Loss3General10.cert.adjust c 24
def gap11 (a b c : ℤ) := den*charge Loss3General11.cert.maxima (table a b c) +
  Loss3General11.cert.adjust c 24
def gap12 (a b c : ℤ) := den*charge Loss3General12.cert.maxima (table a b c) +
  Loss3General12.cert.adjust c 24
def gap13 (a b c : ℤ) := den*charge Loss3General13.cert.maxima (table a b c) +
  Loss3General13.cert.adjust c 24

def low (a b c : ℤ) := decide (gap0 a b c < 0)

theorem lowSweep : sweep low = true := by decide +kernel

def high (a b c : ℤ) := decide (gap1 a b c < 0)

theorem highSweep : sweep high = true := by decide +kernel

def middle (a b c : ℤ) := decide (exceptional a b c) ||
  decide (gap2 a b c < 0) ||
  decide (gap3 a b c < 0) ||
  decide (gap4 a b c < 0) ||
  decide (gap5 a b c < 0) ||
  decide (gap6 a b c < 0) ||
  decide (gap7 a b c < 0) ||
  decide (gap8 a b c < 0) ||
  decide (gap9 a b c < 0) ||
  decide (gap10 a b c < 0) ||
  decide (gap11 a b c < 0) ||
  decide (gap12 a b c < 0) ||
  decide (gap13 a b c < 0)

theorem middleSweep : sweep middle = true := by decide +kernel

theorem reduce (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -3)
    {a b c : ℤ} (q : Census G a b c) : signature G = 24 ∧ exceptional a b c := by
  obtain ⟨h,z⟩ := rep G t q
  have cap := generalCost G (by omega : -G.T 23 = 3) (by decide) (noDouble G t) h z
  have cases : signature G ≤ 22 ∨ 26 ≤ signature G ∨ signature G = 24 := choices G (s := 12)
  rcases cases with s|s|s
  · have l := of_decide_eq_true (sweep_ok q.valid lowSweep)
    exact False.elim ((not_lt_of_ge (cap Loss3General0.cert Loss3General0.ok (s := 22)
      (mul_le_mul_of_nonpos_left s (by decide +kernel : Loss3General0.cert.f.sign ≤ 0)))) l)
  · have u := of_decide_eq_true (sweep_ok q.valid highSweep)
    exact False.elim ((not_lt_of_ge (cap Loss3General1.cert Loss3General1.ok (s := 26)
      (mul_le_mul_of_nonneg_left s (by decide +kernel : 0 ≤ Loss3General1.cert.f.sign)))) u)
  refine ⟨s,?_⟩
  have m := sweep_ok q.valid middleSweep
  simp only [middle,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at m
  rcases m with e|r|r|r|r|r|r|r|r|r|r|r|r
  · exact e
  · exact False.elim ((not_lt_of_ge (cap Loss3General2.cert Loss3General2.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General3.cert Loss3General3.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General4.cert Loss3General4.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General5.cert Loss3General5.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General6.cert Loss3General6.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General7.cert Loss3General7.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General8.cert Loss3General8.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General9.cert Loss3General9.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General10.cert Loss3General10.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General11.cert Loss3General11.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General12.cert Loss3General12.ok (s := 24) (by rw [s]))) r)
  · exact False.elim ((not_lt_of_ge (cap Loss3General13.cert Loss3General13.ok (s := 24) (by rw [s]))) r)

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
