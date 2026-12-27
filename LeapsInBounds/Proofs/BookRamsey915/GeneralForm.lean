module
public import LeapsInBounds.Proofs.BookRamsey915.LogSum

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein Grid SpectralCert BookGraph.Top

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

deriving instance DecidableEq for Piece

structure General where
  w : Weights
  maxima : Ceilings
  f : Form
  floor : ℕ
  balance : ℤ

namespace General

def border (a : General) : Piece :=
  ⟨scaleMoments 49 a.w.border,a.floor,a.balance,false⟩
def ordinary (a : General) (h : ℤ) (i : Kind) : Piece :=
  ⟨a.w.localPoly i,a.floor,a.balance,decide (h = 3 ∧ i = ⟨0,0⟩)⟩

def row (a : General) (h : ℤ) (i : Kind) : Prop :=
  a.ordinary h i ∈ a.f.pieces ∧ (a.w.localPoly i).h = 0 ∧ (a.w.localPoly i).i = 0

instance (a : General) (h : ℤ) (i : Kind) : Decidable (a.row h i) := by unfold row; infer_instance

def valid (h b : ℤ) (a : General) : Bool :=
  decide (a.w.rmax = 0 ∧ a.w.redmin = 0 ∧ (a.w.t2 = 0 ∨ h = 3) ∧
     a.f.seven = 0 ∧ a.f.nine = 0 ∧ a.border ∈ a.f.pieces) &&
  a.f.terms.all (fun f => decide (permitted h f)) &&
  each h b (fun i => decide (a.row h i))

def lo (h b : ℤ) : ℤ := if h = 3 then 188 else if b ≤ 2 then 128 else 96
def hi (h : ℤ) : ℤ := if h = 3 then 304 else if h = 9 then 344 else 352

structure Checked (h b : ℤ) (a : General) : Prop where
  weights : valid h b a = true
  columns : verify a.w h b a.maxima = true
  isolated : atoms 65 a.f = true
  intervals : ∃ neg pos, bands 65 (lo h b) (hi h) a.f neg pos = true

def tile (a : General) : I → Piece
  | none => a.border
  | some i => a.ordinary (-G.T 23) (kind G i)

noncomputable def extra (a : General) (j : I) : ℝ :=
  if (joint G).k j = 0 then a.floor + a.balance*(joint G).t j
  else (a.f.sign:ℝ)*Top.sign G j +
    if j ∈ (joint G).rest then logs ((joint G).t j) a.f.terms else 0

theorem piece_eq (a : General) (p : I) (j : I) (h7 : a.f.seven = 0) (h9 : a.f.nine = 0) :
    contribution a.f (tile G a p) ((joint G).t j) ((joint G).k j) =
    value (tile G a p).poly ((joint G).t j) ((joint G).k j) + extra G a j := by
  cases p <;> simp only [tile,border,ordinary,contribution,extra,Top.sign,
    BasisData.rest,mem_filter,mem_univ,true_and,h7,h9] <;> split_ifs <;>
      solve | norm_num | ring | tauto

lemma inRange (t : -G.T 23 = 3 ∨ -G.T 23 = 9 ∨ -G.T 23 = 11) (j : I) :
    lo (-G.T 23) (doubles G) ≤ 32*|(joint G).t j| ∧
    32*|(joint G).t j| ≤ hi (-G.T 23) := by
  have a := leftBound G j
  have b := rightBound G j
  have d := sq_abs ((joint G).t j)
  have e := abs_nonneg ((joint G).t j)
  have low : (lo (-G.T 23) (doubles G):ℝ) ≤ 32*left G := by
    unfold lo doubles left
    norm_num
    split_ifs <;> norm_num1 <;> omega
  have ge : left G ≤ |(joint G).t j| := by nlinarith only [d,a,e]
  refine ⟨by linarith only [ge,low],?_⟩
  rcases t with h|h|h <;> rw [hi,h] <;>
    have h' := congrArg (Int.cast (R := ℝ)) h <;> norm_num at h' ⊢ <;>
    nlinarith only [d,b,h']

lemma sumExtra (a : General) (h : -G.T 23 ≤ 11)
    (per : ∀ f ∈ a.f.terms, permitted (-G.T 23) f) :
    (a.floor:ℝ)*(2*min (G.cleans.card:ℝ) 13) + a.f.sign*(signature G:ℝ) ≤
      ∑ j, extra G a j := by
  have e (j) : extra G a j =
      (if j ∈ kernelSet G then (a.floor:ℝ)+a.balance*(joint G).t j-a.f.sign*(Top.sign G j:ℝ)
        else 0) + a.f.sign*(Top.sign G j:ℝ) +
      (if j ∈ (joint G).rest then logs ((joint G).t j) a.f.terms else 0) := by
    by_cases v : (joint G).k j = 0
    · simp [extra,kernelSet,BasisData.rest,v]
    simp [extra,kernelSet,v]
  have z : 2*min (G.cleans.card:ℝ) 13 ≤ (kernelSet G).card := by exact_mod_cast floorBound G h
  simp only [e,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,← mul_sum,
    (kernelBalance G).2.1,kernelSign,sum_const,nsmul_eq_mul,signature,Int.cast_sum]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) a.floor),
    logTerms G _ per]

lemma paid (a : General) (p : I) :
    (∑ j, Top.mass G p j*value (tile G a p).poly ((joint G).t j) ((joint G).k j)) =
      (payment G a.w p:ℝ) := by
  rw [score_eq]; cases p <;> simp [tile,border,ordinary,payment,scale_score]

theorem spectralBound (t : -G.T 23 = 3 ∨ -G.T 23 = 9 ∨ -G.T 23 = 11)
    {a : General} (h : Checked (-G.T 23) (doubles G) a) :
    den*((∑ i, payment G a.w i) + a.floor*(2*min (G.cleans.card:ℤ) 13) +
      a.f.sign*signature G) ≤ 50*a.f.node := by
  have v := h.weights
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨_,_,_,h7,h9,mem⟩,per⟩,rows⟩ := v
  obtain ⟨neg,pos,b⟩ := h.intervals
  have localMem (i) : tile G a i ∈ a.f.pieces := by
    cases i with
    | none => exact mem
    | some i => exact (of_decide_eq_true (each_ok rows _ (legal G i))).1
  have bound (i j : I) :
      Top.mass G i j * ((den:ℝ)*(value (tile G a i).poly ((joint G).t j) ((joint G).k j) +
        extra G a j)) ≤ Top.mass G i j * a.f.node := by
    by_cases nz : Top.mass G i j = 0
    · simp [nz]
    rw [← piece_eq G a i j h7 h9]
    have r := inRange G t j
    refine mul_le_mul_of_nonneg_left
      (sound h.isolated b (localMem i) (by norm_num; exact (joint G).value j) r.1 r.2 ?_ ?_)
        (sq_nonneg _)
    · cases i with
      | none => simp [tile,border]
      | some i =>
        simp only [tile,ordinary,decide_eq_true_eq]
        exact fun e => cleanSupport G i e.2 j nz
    exact fun x y z f hf => logNZ G j x y z f (per f hf)
  have u := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j
  have e (i j) (r y : ℝ) : Top.mass G i j*(den*(r+y)) =
      den*(Top.mass G i j*r) + den*(Top.mass G i j*y) := by ring
  simp only [e,sum_add_distrib,← mul_sum,paid,← sum_mul,Top.rowMass,
    sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul] at u
  rw [sum_comm (f := fun i j => Top.mass G i j*extra G a j)] at u
  simp only [← sum_mul,Top.colMass,one_mul] at u
  have p := sumExtra G a (by omega) per
  have r : (den:ℝ)*((∑ i, (payment G a.w i:ℝ))+(a.floor:ℝ)*(2*min (G.cleans.card:ℝ) 13)+
      a.f.sign*(signature G:ℝ)) ≤ 50*a.f.node := by
    norm_num [den] at p u ⊢
    linarith only [u,p]
  exact_mod_cast r

def adjust (a : General) (c s : ℤ) :=
  100*a.f.node - 2*den*(a.floor*(2*min c 13)+a.f.sign*s)

theorem bound (t : -G.T 23 = 3 ∨ -G.T 23 = 9 ∨ -G.T 23 = 11)
    {a : General} (h : Checked (-G.T 23) (doubles G) a) :
    0 ≤ den*upperCost G a.maxima + a.adjust G.cleans.card (signature G) := by
  have v := h.weights
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨⟨m,r,x,_⟩,_⟩,rows⟩ := v
  have low := graph_lower G a.w (by omega) (.inl r) (by omega) (by
    intro i hi
    exact (of_decide_eq_true (each_ok rows i hi)).2)
  rw [m] at low
  have high := graph_upper G h.columns
  have y := spectralBound G t h
  norm_num [adjust,den] at low y ⊢
  linarith only [y,high,low]

end General
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
