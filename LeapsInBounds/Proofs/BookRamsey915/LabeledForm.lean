module
public import LeapsInBounds.Proofs.BookRamsey915.UnitFourth
public import LeapsInBounds.Proofs.BookRamsey915.Tight
public import LeapsInBounds.Proofs.BookRamsey915.Prices

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

noncomputable section
open Matrix BookGraph.Top Grid SpectralCert
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "K" => kernelSet G
local notation "C" => G.cleans
local notation "J" => (fun i : V => univ.erase i)

structure Rate where
  w : Weights
  f : Form
  floor : ℕ
  balance : ℤ
  price : Kind → Price
  unit4 : ℕ
  low4 : ℕ

namespace Rate
variable (a : Rate)

def poly (k : Kind) :=
  if k = borderId then scaleMoments 49 a.w.border
  else if k = unitId then
    { a.w.localPoly k with i := (a.w.localPoly k).i+a.low4-a.unit4 }
  else a.w.localPoly k

def tile (k : Kind) : Piece :=
  ⟨a.poly k,a.floor+(a.price k).base,a.balance+(a.price k).slope,decide (k = cleanId)⟩

def ready : Bool :=
  decide (a.w.redmin = 0 ∧ (a.price cleanId).ker = 0 ∧
    (a.price cleanId).plus = 0 ∧ (a.price cleanId).minus = 0) &&
  a.f.terms.all (fun f => decide (permitted 3 f)) &&
  ids.all (fun k => decide (a.tile k ∈ a.f.pieces)) &&
  each 3 0 (fun k => decide ((a.w.localPoly k).h = 0 ∧ (a.w.localPoly k).i = 0))

def lo (v : ℤ) : ℤ := if v ≤ 2 then 189 else 188
def hi (v : ℤ) : ℤ := if v ≤ 2 then 298 else 304

structure Checked (v : ℤ) : Prop where
  weights : a.ready = true
  isolated : atoms 65 a.f = true
  intervals : ∃ neg pos, bands 65 (lo v) (hi v) a.f neg pos = true

def general : General :=
  ⟨a.w,⟨fun _ => 0,fun _ _ => 0⟩,a.f,a.floor,a.balance⟩

def added (p : I) (j : I) : ℝ :=
  if j ∈ K then ((a.price (tag G p)).base:ℝ)+(a.price (tag G p)).slope*(joint G).t j else 0

open scoped Classical in
def hit (r : ℤ) := univ.filter fun j => (joint G).t j = r
def mult (r : ℤ) : ℤ := (hit G r).card

def bonus (j : I) : ℝ :=
  General.extra G a.general j +
  (if j ∈ hit G 7 then a.f.seven else 0) + (if j ∈ hit G 9 then a.f.nine else 0)

lemma pieceEq (p j : I) :
    contribution a.f (a.tile (tag G p)) ((joint G).t j) ((joint G).k j) =
    value (a.poly (tag G p)) ((joint G).t j) ((joint G).k j) + bonus G a j + added G a p j := by
  have v := (joint G).value j
  have q : (joint G).k j = 0 → (joint G).t j ≠ 7 ∧ (joint G).t j ≠ 9 := by
    intro x; constructor <;> intro t <;> rw [t,x] at v <;> norm_num at v
  simp only [contribution,tile,bonus,added,General.extra,general,Top.sign,
    BasisData.rest,kernelSet,hit,mem_filter,mem_univ,true_and]
  push_cast
  norm_num
  by_cases z : (joint G).k j = 0
  · simp [z,(q z).1,(q z).2]; ring
  simp only [z,not_false_eq_true,ite_false,true_and]
  split_ifs <;> first | tauto | (exfalso; linarith) | ring

lemma collectAdded (p : I) :
    (∑ j, Top.mass G p j*added G a p j) = Price.row G (a.price (tag G p)) p := by
  unfold added Price.row
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]

def correction : I → ℤ
  | none => 0
  | some i => if kind G i = unitId then ((a.low4:ℤ)-a.unit4)*fourth G i else 0

lemma pay (p : I) :
    (∑ j, Top.mass G p j*value (a.poly (tag G p)) ((joint G).t j) ((joint G).k j)) =
      ((payment G a.w p:ℝ) + correction G a p) := by
  rw [score_eq]
  cases p with
  | none => simp [tag,poly,scale_score,correction,payment]
  | some i =>
    have ne : kind G i ≠ borderId := by
      have := G.range_low rfl i; simp [kind,borderId]; omega
    by_cases h : kind G i = unitId
    · rw [tag,poly,ite_eq_right ne,ite_eq_left h,payment,correction,ite_eq_left h]
      simp only [score,fourth]
      push_cast; ring
    simp [tag,poly,ne,h,payment,correction]

lemma interval (t : G.T 23 = -3) (v : ℤ) (e : Three.count G 0 6 = v) (j : I) :
    lo v ≤ 32*|(joint G).t j| ∧ 32*|(joint G).t j| ≤ hi v := by
  by_cases b : v ≤ 2
  · have u := Three.tightBound G t (e.trans_le b) j
    have z := leftBound G j
    rw [left,ite_eq_left t] at z
    simp only [lo,hi,ite_eq_left b]
    have x := sq_abs ((joint G).t j)
    have y := abs_nonneg ((joint G).t j)
    norm_num
    constructor <;> nlinarith only [x,y,z,u]
  have r := General.inRange G (Or.inl (by omega)) j
  rw [show -G.T 23 = 3 by omega] at r
  simpa [lo,hi,b,General.lo,General.hi] using r

end Rate
end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
