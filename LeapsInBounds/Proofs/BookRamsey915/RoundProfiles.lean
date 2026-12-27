module
public import LeapsInBounds.Proofs.BookRamsey915.ProjectionFilter
public import LeapsInBounds.Proofs.BookRamsey915.SplitSweep
public import LeapsInBounds.Proofs.BookRamsey915.GeneralForm

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Round
open Columns

set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

structure Counts where
  c : ℤ
  l3 : ℤ
  l4 : ℤ
  l5 : ℤ
  l6 : ℤ
  l7 : ℤ
  h2 : ℤ
  h3 : ℤ
  h4 : ℤ
  h5 : ℤ
  h6 : ℤ
  h7 : ℤ
  f3 : ℤ
  f4 : ℤ
  f5 : ℤ
  f6 : ℤ

namespace Counts
variable (n : Counts)

def f2 (b : ℤ) := b-n.f3-n.f4-n.f5-n.f6
def h1 (h b : ℤ) := h-2*b-n.h2-n.h3-n.h4-n.h5-n.h6-n.h7
def p (h b : ℤ) := h-2*b+n.h2+2*n.h3+3*n.h4+4*n.h5+5*n.h6+6*n.h7
def y (b : ℤ) := 2*b+n.f3+2*n.f4+3*n.f5+4*n.f6
def l2 (h b : ℤ) := (if h = 9 then 11 else 8)-4*b+n.c-2*n.l3-3*n.l4-4*n.l5-5*n.l6-6*n.l7-
  n.h2-2*n.h3-3*n.h4-4*n.h5-5*n.h6-6*n.h7-n.f3-2*n.f4-3*n.f5-4*n.f6
def l1 (h b : ℤ) := 49-h+b-n.c-n.l2 h b-n.l3-n.l4-n.l5-n.l6-n.l7
def internal (h b : ℤ) :=
  (if h = 9 then 120 else 133)+14*b-n.p h b-
    (2*n.l2 h b+6*n.l3+12*n.l4+20*n.l5+30*n.l6+42*n.l7+
    2*n.h2+6*n.h3+12*n.h4+20*n.h5+30*n.h6+42*n.h7+
    2*n.f2 b+6*n.f3+12*n.f4+20*n.f5+30*n.f6)
def cut (h b : ℤ) := 2*n.p h b+8*n.y b-n.internal h b
def table (h b : ℤ) : Histogram :=
  [(⟨0,0⟩,n.c),(⟨0,1⟩,n.l1 h b),(⟨0,2⟩,n.l2 h b),(⟨0,3⟩,n.l3),
   (⟨0,4⟩,n.l4),(⟨0,5⟩,n.l5),(⟨0,6⟩,n.l6),(⟨0,7⟩,n.l7),
   (⟨1,1⟩,n.h1 h b),(⟨1,2⟩,n.h2),(⟨1,3⟩,n.h3),(⟨1,4⟩,n.h4),
   (⟨1,5⟩,n.h5),(⟨1,6⟩,n.h6),(⟨1,7⟩,n.h7),(⟨2,2⟩,n.f2 b),
   (⟨2,3⟩,n.f3),(⟨2,4⟩,n.f4),(⟨2,5⟩,n.f5),(⟨2,6⟩,n.f6)]

def budget (h b : ℤ) :=
  let u := n.h1 h b
  let f := max 0 (2*n.l1 h b-((if h = 9 then 60 else 57)-3*b-n.p h b-n.y b)-
    (n.cut h b-extra h b (n.y b))/2)
  45*f+(if u = 0 then 0 else 145)+61*u ≤ 2*(129*(50-2*min n.c 13)-
    16*(194-2*h)-4*(3+3*h-2*b))

def rows (h b : ℤ) : Prop :=
  h = 9 → b = 0 →
    (0 < n.h6 → 22-n.c+max 0 (12-n.cut h b) ≤ 28 ∧
      30-n.c-n.h1 h b+max 0 (12-n.cut h b) ≤ 28) ∧
    (0 < n.h5 → 29-n.c-n.h1 h b+max 0 (10-n.cut h b) ≤ 30)

def passes (h b : ℤ) : Prop :=
  0 ≤ n.l1 h b ∧ 0 ≤ n.internal h b ∧ n.internal h b%2 = 0 ∧ 0 ≤ n.cut h b ∧
  n.budget h b ∧ n.rows h b

instance (h b : ℤ) : Decidable (n.passes h b) := by
  unfold passes budget rows
  dsimp only
  infer_instance

structure Valid (h b : ℤ) : Prop where
  clean : 1 ≤ n.c ∧ n.c ≤ 14 ∧ 3*(h+2*b)+h ≤ 52+2*n.c
  upper : h = 9 → n.l7 = 0 ∧ n.h7 = 0 ∧ n.f6 = 0
  fs : 0 ≤ n.f6 ∧ 0 ≤ n.f5 ∧ 0 ≤ n.f4 ∧ 0 ≤ n.f3 ∧ 0 ≤ n.f2 b
  hs : 0 ≤ n.h7 ∧ 0 ≤ n.h6 ∧ 0 ≤ n.h5 ∧ 0 ≤ n.h4 ∧ 0 ≤ n.h3 ∧ 0 ≤ n.h2 ∧ 0 ≤ n.h1 h b
  ls : 0 ≤ n.l7 ∧ 0 ≤ n.l6 ∧ 0 ≤ n.l5 ∧ 0 ≤ n.l4 ∧ 0 ≤ n.l3 ∧ 0 ≤ n.l2 h b
  thin : n.c*(n.h1 h b+2) ≤ 65
  degree : (h-3)/2 ≤ h-n.h1 h b-2*n.f2 b
  ok : n.passes h b

end Counts

def sweep (h b c : ℤ) (p : Counts → Bool) :=
  !decide (3*(h+2*b)+h ≤ 52+2*c) ||
  through (if h = 9 then 0 else b) fun f6 =>
  through (b-f6) fun f5 => through (b-f6-f5) fun f4 => through (b-f6-f5-f4) fun f3 =>
  let a := h-2*b
  let e := (if h = 9 then 11 else 8)-4*b+c-f3-2*f4-3*f5-4*f6
  through (if h = 9 then 0 else min a (e/6)) fun h7 =>
  through (min (a-h7) ((e-6*h7)/5)) fun h6 =>
  through (min (a-h7-h6) ((e-6*h7-5*h6)/4)) fun h5 =>
  through (min (a-h7-h6-h5) ((e-6*h7-5*h6-4*h5)/3)) fun h4 =>
  through (min (a-h7-h6-h5-h4) ((e-6*h7-5*h6-4*h5-3*h4)/2)) fun h3 =>
  through (min (a-h7-h6-h5-h4-h3) (e-6*h7-5*h6-4*h5-3*h4-2*h3)) fun h2 =>
  let u := a-h7-h6-h5-h4-h3-h2
  !decide (c*(u+2) ≤ 65 ∧ (h-3)/2 ≤ h-u-2*(b-f6-f5-f4-f3)) ||
  let r := e-6*h7-5*h6-4*h5-3*h4-2*h3-h2
  through (if h = 9 then 0 else r/6) fun l7 =>
  through ((r-6*l7)/5) fun l6 => through ((r-6*l7-5*l6)/4) fun l5 =>
  through ((r-6*l7-5*l6-4*l5)/3) fun l4 =>
  through ((r-6*l7-5*l6-4*l5-3*l4)/2) fun l3 =>
    let n := Counts.mk c l3 l4 l5 l6 l7 h2 h3 h4 h5 h6 h7 f3 f4 f5 f6
    !decide (n.passes h b) || p n

lemma accept {P : Prop} [Decidable P] {x : Bool} (a : (!decide P || x) = true) (b : P) :
    x = true := by simpa [b] using a

theorem sweep_ok {h b : ℤ} {n : Counts} (v : n.Valid h b) {p : Counts → Bool}
    (a : sweep h b n.c p = true) : p n = true := by
  have z := v.upper
  have f := v.fs
  have g := v.hs
  have l := v.ls
  unfold Counts.f2 at f
  unfold Counts.h1 at g
  unfold Counts.l2 at l
  have r := accept a v.clean.2.2
  have r := through_ok r n.f6 (by omega) (by omega)
  have r := through_ok r n.f5 (by omega) (by omega)
  have r := through_ok r n.f4 (by omega) (by omega)
  have r := through_ok r n.f3 (by omega) (by omega)
  have r := through_ok r n.h7 (by omega) (by omega)
  have r := through_ok r n.h6 (by omega) (by omega)
  have r := through_ok r n.h5 (by omega) (by omega)
  have r := through_ok r n.h4 (by omega) (by omega)
  have r := through_ok r n.h3 (by omega) (by omega)
  have r := through_ok r n.h2 (by omega) (by omega)
  have r := accept r ⟨by have := v.thin; unfold Counts.h1 at this; convert this using 2; ring,
    by have := v.degree; unfold Counts.h1 Counts.f2 at this; omega⟩
  have r := through_ok r n.l7 (by omega) (by omega)
  have r := through_ok r n.l6 (by omega) (by omega)
  have r := through_ok r n.l5 (by omega) (by omega)
  have r := through_ok r n.l4 (by omega) (by omega)
  have r := through_ok r n.l3 (by omega) (by omega)
  exact accept r v.ok

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Round
