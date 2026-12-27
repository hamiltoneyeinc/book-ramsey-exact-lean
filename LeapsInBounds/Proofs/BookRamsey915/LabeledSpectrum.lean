module
public import LeapsInBounds.Proofs.BookRamsey915.LabeledForm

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

namespace Rate

def lower (r : Rate) (c σ u v : ℤ) :=
  r.floor*(2*min c 13)+r.f.sign*σ+r.f.seven*u+r.f.nine*v

lemma bonusBound (t : G.T 23 = -3) (r : Rate) (p : ∀ f ∈ r.f.terms, permitted 3 f) :
    (r.lower G.cleans.card (signature G) (mult G 7) (mult G 9):ℝ) ≤ ∑ j, bonus G r j := by
  have b := General.sumExtra G r.general (by omega) (by rw [t]; exact p)
  unfold bonus
  simp only [apply_ite (Int.cast (R := ℝ)),Int.cast_zero]
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,univ_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  simp only [general] at b ⊢
  unfold lower mult
  push_cast
  norm_num at b ⊢
  linarith only [b]

def target (r : Rate) (a b c σ u v : ℤ) :=
  r.lower c σ u v + charges r.price (table a b c) c

theorem spectral (t : G.T 23 = -3) {a b c : ℤ} (q : Three.Census G a b c)
    {r : Rate} (h : r.Checked (16-3*a-b-c)) :
    den*((∑ i, (payment G r.w i+correction G r i))+
      r.target a b c (signature G) (mult G 7) (mult G 9)) ≤ 50*r.f.node := by
  have ready := h.weights
  simp only [Rate.ready,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ready
  obtain ⟨⟨⟨⟨_,k,u,v⟩,per⟩,mem⟩,_⟩ := ready
  have cl : r.price cleanId = ⟨0,0,0⟩ := by
    cases e : r.price cleanId
    rw [e] at k u v
    dsimp at k u v
    rw [k,u,v]
  obtain ⟨n,o,bnd⟩ := h.intervals
  have bound (i j : I) :
      Top.mass G i j * ((den:ℝ)*(value (r.poly (tag G i)) ((joint G).t j) ((joint G).k j) +
        bonus G r j+added G r i j)) ≤ Top.mass G i j * r.f.node := by
    by_cases nz : Top.mass G i j = 0
    · simp [nz]
    rw [← pieceEq G r i j]
    have z := interval G t _ q.normal6 j
    refine mul_le_mul_of_nonneg_left
      (sound h.isolated bnd (mem _ (covered G t i)) (by norm_num; exact (joint G).value j) z.1 z.2
        ?_ ?_) (sq_nonneg _)
    · intro l
      simp only [tile,decide_eq_true_eq] at l
      cases i with
      | none => exact absurd l (by change borderId ≠ cleanId; decide)
      | some i => exact cleanSupport G i l j nz
    exact fun x y z f hf => logNZ G j x y z f (by rw [t]; exact per f hf)
  have w := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bound i j
  have e (i j) (l m n : ℝ) : Top.mass G i j*(den*(l+m+n)) =
      den*(Top.mass G i j*l)+den*(Top.mass G i j*m)+den*(Top.mass G i j*n) := by ring
  simp only [e,sum_add_distrib,← mul_sum,pay,collectAdded,← sum_mul,Top.rowMass,
    sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul] at w
  rw [sum_comm (f := fun i j => Top.mass G i j*bonus G r j)] at w
  simp only [← sum_mul,Top.colMass,one_mul] at w
  have z := bonusBound G t r per
  have y := priceSum G t q r.price cl
  have cc := (rep G t q).2
  rw [← cc] at z
  have l : (den:ℝ)*((∑ i, ((payment G r.w i:ℝ)+correction G r i))+
      r.target a b c (signature G) (mult G 7) (mult G 9)) ≤ 50*r.f.node := by
    simp only [target,Int.cast_add,sum_add_distrib]
    norm_num [den] at w y z ⊢
    linarith only [w,z,y]
  exact_mod_cast l

theorem ledger (t : G.T 23 = -3) {a b c : ℤ} (q : Three.Census G a b c)
    {r : Rate} (h : r.Checked (16-3*a-b-c)) :
    den*(r.target a b c (signature G) (mult G 7) (mult G 9)-r.w.rmax*G.redMass) ≤
      50*r.f.node+den*((∑ i, bill G r.w i)-(∑ i, correction G r i)) := by
  have w := h.weights
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at w
  have g := graph_lower G r.w (by omega) (.inl w.1.1.1.1) (.inr t) (by
    intro i hi
    rw [t,noDouble G t] at hi
    exact of_decide_eq_true (each_ok w.2 _ hi))
  have v := spectral G t q h
  rw [sum_add_distrib] at v
  norm_num [den] at g v ⊢
  linarith only [g,v]

end Rate
end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
