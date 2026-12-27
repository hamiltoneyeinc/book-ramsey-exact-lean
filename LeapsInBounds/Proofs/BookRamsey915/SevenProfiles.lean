module
public import LeapsInBounds.Proofs.BookRamsey915.MaxRow
public import LeapsInBounds.Proofs.BookRamsey915.SevenScore

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.SevenProfiles
open Columns Seven

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Counts where
  c : ℤ
  l3 : ℤ
  l4 : ℤ
  l5 : ℤ
  h2 : ℤ
  h3 : ℤ
  h4 : ℤ
  h5 : ℤ
  f3 : ℤ
  f4 : ℤ

namespace Counts
variable (n : Counts)

def f2 (b : ℤ) := b-n.f3-n.f4
def h1 (b : ℤ) := 7-2*b-n.h2-n.h3-n.h4-n.h5
def p (b : ℤ) := 7-2*b+n.h2+2*n.h3+3*n.h4+4*n.h5
def y (b : ℤ) := 2*b+n.f3+2*n.f4
def l2 (b : ℤ) := 14-4*b+n.c-2*n.l3-3*n.l4-4*n.l5-n.h2-2*n.h3-3*n.h4-4*n.h5-n.f3-2*n.f4
def l1 (b : ℤ) := 42+b-n.c-n.l2 b-n.l3-n.l4-n.l5
def internal (b : ℤ) :=
  168+11*b-n.p b-(63-3*b+2*n.l2 b+6*n.l3+12*n.l4+20*n.l5+
    2*n.h2+6*n.h3+12*n.h4+20*n.h5+2*n.f2 b+6*n.f3+12*n.f4)
def cut (b : ℤ) := 2*n.p b+8*n.y b-n.internal b

def table (b : ℤ) : Histogram :=
  [(⟨0,0⟩,n.c),(⟨0,1⟩,n.l1 b),(⟨0,2⟩,n.l2 b),(⟨0,3⟩,n.l3),(⟨0,4⟩,n.l4),(⟨0,5⟩,n.l5),
   (⟨1,1⟩,n.h1 b),(⟨1,2⟩,n.h2),(⟨1,3⟩,n.h3),(⟨1,4⟩,n.h4),(⟨1,5⟩,n.h5),
   (⟨2,2⟩,n.f2 b),(⟨2,3⟩,n.f3),(⟨2,4⟩,n.f4)]

def passes (b : ℤ) : Prop :=
  0 ≤ n.l1 b ∧ n.c*(n.h1 b+2) ≤ 65 ∧ 0 ≤ n.internal b ∧ n.internal b%2 = 0 ∧
  0 ≤ n.cut b ∧ (b = 0 → 0 < n.h5 → n.p b-n.c+max 0 (10-n.cut b) ≤ 21)

instance (b : ℤ) : Decidable (n.passes b) := by unfold passes; infer_instance

def valid (b : ℤ) : Prop :=
  1 ≤ n.c ∧ n.c ≤ 14 ∧ 0 ≤ n.f4 ∧ 0 ≤ n.f3 ∧ 0 ≤ n.f2 b ∧
  0 ≤ n.h5 ∧ 0 ≤ n.h4 ∧ 0 ≤ n.h3 ∧ 0 ≤ n.h2 ∧ 0 ≤ n.h1 b ∧
  0 ≤ n.l5 ∧ 0 ≤ n.l4 ∧ 0 ≤ n.l3 ∧ 0 ≤ n.l2 b ∧ n.passes b

end Counts

def sweep (b c : ℤ) (p : Counts → Bool) :=
  through b fun f4 => through (b-f4) fun f3 =>
  let a := 7-2*b
  let e := 14-4*b+c-f3-2*f4
  through (min a (e/4)) fun h5 =>
  through (min (a-h5) ((e-4*h5)/3)) fun h4 =>
  through (min (a-h5-h4) ((e-4*h5-3*h4)/2)) fun h3 =>
  through (min (a-h5-h4-h3) (e-4*h5-3*h4-2*h3)) fun h2 =>
  let r := e-4*h5-3*h4-2*h3-h2
  through (r/4) fun l5 => through ((r-4*l5)/3) fun l4 =>
  through ((r-4*l5-3*l4)/2) fun l3 =>
    let n := Counts.mk c l3 l4 l5 h2 h3 h4 h5 f3 f4
    !decide (n.passes b) || p n

theorem sweep_ok {b : ℤ} {n : Counts} (v : n.valid b) {p : Counts → Bool}
    (h : sweep b n.c p = true) : p n = true := by
  have t := v
  unfold Counts.valid Counts.f2 Counts.h1 Counts.l2 at t
  have a := through_ok h n.f4 (by omega) (by omega)
  have f := through_ok a n.f3 (by omega) (by omega)
  have g := through_ok f n.h5 (by omega) (by omega)
  have i := through_ok g n.h4 (by omega) (by omega)
  have j := through_ok i n.h3 (by omega) (by omega)
  have k := through_ok j n.h2 (by omega) (by omega)
  have l := through_ok k n.l5 (by omega) (by omega)
  have m := through_ok l n.l4 (by omega) (by omega)
  have o := through_ok m n.l3 (by omega) (by omega)
  have hp : n.passes b := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  change (!decide (n.passes b) || p n) = true at o
  simpa [hp] using o

def kinds : List Kind :=
  [⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨0,4⟩,⟨0,5⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,
    ⟨1,4⟩,⟨1,5⟩,⟨2,2⟩,⟨2,3⟩,⟨2,4⟩]

variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

theorem census (t : G.T 23 = -7) :
    ∃ n : Counts, n.valid (doubles G) ∧ Represents G (n.table (doubles G)) := by
  let b := doubles G
  let p := fun x r => population G ⟨x,r⟩
  let n : Counts := ⟨p 0 0,p 0 3,p 0 4,p 0 5,p 1 2,p 1 3,p 1 4,p 1 5,p 2 3,p 2 4⟩
  have all : each 7 1 (fun i => decide (i ∈ kinds)) = true := by decide +kernel
  have v := histogram G (ks := kinds) (by decide +kernel) (by
    intro i hi
    apply of_decide_eq_true (each_ok all i ?_)
    unfold allowed at hi ⊢
    rw [t] at hi
    norm_num at hi ⊢
    omega)
  have a := facts G v (by omega)
  rw [t,neg_neg] at a
  obtain ⟨len,loss,db,mass,energy,ev,lo,hi,clean,thin⟩ := a
  norm_num [total,kinds,Kind.v,massSquare] at len loss db mass energy hi
  have e2 : n.f2 b = p 2 2 := by unfold Counts.f2 n p b; dsimp; omega
  have e1 : n.h1 b = p 1 1 := by unfold Counts.h1 n p b; dsimp; omega
  have l2 : n.l2 b = p 0 2 := by unfold Counts.l2 n p b; dsimp; omega
  have l1 : n.l1 b = p 0 1 := by unfold Counts.l1; rw [l2]; unfold n p b; dsimp; omega
  have internal : n.internal b = G.internalMass := by
    unfold Counts.internal Counts.p
    rw [e2,l2]
    unfold n p b; dsimp; omega
  have cut : n.cut b = total (n.table b) massSquare-G.internalMass := by
    unfold Counts.cut
    rw [internal]
    norm_num [Counts.table,total,massSquare,Counts.p,Counts.y,Counts.f2,Counts.h1]
    ring
  have rep : Represents G (n.table b) := by
    unfold Counts.table
    rw [l1,l2,e1,e2]
    exact v
  have bound : 0 ≤ n.cut b := by
    rw [cut]
    exact sub_nonneg.mpr (facts G rep (by omega)).upper
  have row : b = 0 → 0 < n.h5 → n.p b-n.c+max 0 (10-n.cut b) ≤ 21 := by
    intro z pos
    have r := maxRow G rep z 5 5 pos
    have s : total (n.table b) (shortage 5) = 35-n.p b+n.c := by
      norm_num [Counts.table,total,shortage,Counts.p,Counts.h1,z]; ring
    rw [s,t,← cut] at r
    omega
  refine ⟨n,?_,rep⟩
  change n.valid b
  unfold Counts.valid Counts.passes
  rw [e2,e1,l1,l2,internal]
  exact ⟨clean.1,clean.2.1,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,
    pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,
    pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,
    thin,lo,ev,bound,row⟩

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.SevenProfiles
