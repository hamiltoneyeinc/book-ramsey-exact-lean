module
public import LeapsInBounds.Proofs.BookRamsey915.SevenScore
public import LeapsInBounds.Proofs.BookRamsey915.Charge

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

open Real BasisData

def permitted (h : ℤ) (f : Term) : Prop :=
  (f.p = 0 ∧ ((f.q = 1 ∧ f.c = 0) ∨ (f.q = 2 ∧ f.c = -1) ∨
    (f.q = 1 ∧ f.c = -1) ∨ (f.q = 3 ∧ f.c = -1) ∨ (f.q = 3 ∧ f.c = -2))) ∨
  (h = 3 ∧ ((f.p = 5 ∧ f.q = -5 ∧ f.c = 1) ∨ (f.p = 1 ∧ f.q = 1 ∧ f.c = -1) ∨
    (f.p = 11 ∧ f.q = -12 ∧ f.c = 3)))

set_option synthInstance.maxSize 512 in
instance (h : ℤ) (f : Term) : Decidable (permitted h f) := by unfold permitted; infer_instance

lemma factors (f : Term) (h : permitted (-G.T 23) f) :
    ∃ k, Available G k ∧ ∀ j, f.eval ((joint G).t j) = factorValue G k j := by
  rcases h with ⟨p,⟨q,c⟩|⟨q,c⟩|⟨q,c⟩|⟨q,c⟩|⟨q,c⟩⟩|⟨t,⟨p,q,c⟩|⟨p,q,c⟩|⟨p,q,c⟩⟩
  · exact ⟨7,.inl (by decide),fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]⟩
  · exact ⟨8,.inl (by decide),fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]; ring⟩
  · exact ⟨9,.inl (by decide),fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]; ring⟩
  · exact ⟨23,.inl (by decide),fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]; ring⟩
  · exact ⟨25,.inl (by decide),fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]; ring⟩
  · exact ⟨32,.inr ⟨by omega,by decide,by decide⟩,
      fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]⟩
  · exact ⟨34,.inr ⟨by omega,by decide,by decide⟩,
      fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]⟩
  exact ⟨35,.inr ⟨by omega,by decide,by decide⟩,
    fun j => by norm_num [Term.eval,p,q,c,factorValue,factor,root]⟩

lemma logTerms (fs : List Term) (h : ∀ f ∈ fs, permitted (-G.T 23) f) :
    0 ≤ ∑ j ∈ (joint G).rest, logs ((joint G).t j) fs := by
  induction fs with
  | nil => simp [logs]
  | cons f fs ih =>
    obtain ⟨k,hk,e⟩ := factors G f (h f (by simp))
    simp only [logs,e,sum_add_distrib,← mul_sum,← sum_div]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (factorLog G k hk)
      (log_pos (by norm_num)).le)) (ih fun g hg => h g (by simp [hg]))

lemma logNZ (j : I) (a : (joint G).k j ≠ 0) (b : (joint G).t j ≠ 7)
    (c : (joint G).t j ≠ 9) (f : Term) (h : permitted (-G.T 23) f) :
    f.eval ((joint G).t j) ≠ 0 := by
  obtain ⟨k,hk,e⟩ := factors G f h
  rw [e]
  exact factorNZ G k hk j (mem_filter.mpr ⟨mem_univ _,a,b,c⟩)

lemma kernelSign : (∑ j ∈ kernelSet G, (Top.sign G j:ℝ)) = 0 := by
  have pos : 0 < Real.sqrt 65 := by positivity
  apply (mul_eq_zero.mp (show Real.sqrt 65 * (∑ j ∈ kernelSet G, (Top.sign G j:ℝ)) = 0 from
    ?_)).resolve_left pos.ne'
  rw [mul_sum,← (kernelBalance G).2.1]
  refine sum_congr rfl fun j hj => ?_
  have h := (joint G).value j
  rw [(mem_filter.mp hj).2] at h
  have a : Real.sqrt 65 = |(joint G).t j| := by
    rw [show (65:ℝ) = (joint G).t j^2 by linarith,Real.sqrt_sq_eq_abs]
  rw [a,Top.sign]
  split
  next b => rw [abs_of_nonneg b]; norm_num
  next b => rw [abs_of_neg (lt_of_not_ge b)]; norm_num

lemma cleanSupport (i : V) (x : kind G i = ⟨0,0⟩) (j : I)
    (nz : Top.mass G (some i) j ≠ 0) : (joint G).k j = 0 := by
  have l : G.low i = 0 := congrArg Kind.x x
  have m := twiceR G i
  rw [x] at m
  have hc : i ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,by unfold low at l; omega,m.symm⟩
  have row (k : I) : defic G (some i) k = 0 := by
    change (D G (some i) k:ℝ) = 0
    cases k with
    | none => rw [Five.d0,l]; norm_num
    | some k => simp [ord,G.clean_zero49 hc,d,l]
  have e := (joint G).ku (some i) j
  rw [Matrix.mul_apply] at e
  simp only [row,zero_mul,sum_const_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left fun b => nz (by simp [Top.mass,b])

lemma floorBound (h : -G.T 23 ≤ 11) :
    2*min G.cleans.card 13 ≤ (kernelSet G).card := by
  obtain ⟨_,_,b,be,bc,n,r⟩ := kernelBalance G
  have c := (cleansRange G h).2.1
  have p : G.cleans.card ≤ 14 := by omega
  rw [Nat.even_iff] at be
  have arithmetic : ∀ a d : ℕ, a ≤ 14 → d ≤ a → d%2 = 0 →
      (4*(a:ℤ))^2 ≤ ((a:ℤ)-d)*(a*(a+15:ℤ)-65*d) →
      2*min a 13+d ≤ 2*a := by
    have ck : GenericCert.visit (fun a => GenericCert.visit (fun d =>
        decide (d ≤ a → d%2 = 0 → (4*(a:ℤ))^2 ≤ ((a:ℤ)-d)*(a*(a+15:ℤ)-65*d) →
          2*min a 13+d ≤ 2*a)) 0 15) 0 15 = true := by decide +kernel
    intro a d ha hd
    have aa := GenericCert.visited (i := a) ck (by omega) (by omega)
    have dd := GenericCert.visited (i := d) aa (by omega) (by omega)
    rw [decide_eq_true_eq] at dd
    exact dd hd
  have v := arithmetic _ _ p bc be r
  omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
