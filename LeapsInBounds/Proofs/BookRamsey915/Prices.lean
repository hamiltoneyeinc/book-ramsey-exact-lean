module
public import LeapsInBounds.Proofs.BookRamsey915.KernelFees

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

noncomputable section
open Matrix BookGraph.Top
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "K" => kernelSet G
local notation "C" => G.cleans
local notation "J" => (fun i : V => univ.erase i)

def borderId : Kind := ⟨-1,0⟩
def cleanId : Kind := ⟨0,0⟩
def unitId : Kind := ⟨0,1⟩
def ids : List Kind := [borderId,cleanId,unitId,⟨0,2⟩,⟨0,3⟩,⟨1,2⟩,⟨1,3⟩]

def tag : I → Kind
  | none => borderId
  | some i => kind G i

def members (k : Kind) := univ.filter fun i => tag G i = k

lemma covered (t : G.T 23 = -3) (i : I) : tag G i ∈ ids := by
  cases i with
  | none => change borderId ∈ ids; decide
  | some v =>
    rcases Three.types G t v with ⟨x,a|a|a|a⟩|⟨x,⟨_,a⟩|⟨_,a⟩⟩ <;>
      norm_num [tag,kind,x,a,ids,cleanId,unitId,borderId]

lemma outsideClean (i : I) (a : tag G i ≠ cleanId) : exterior G i := by
  rintro v hv rfl
  exact a (cleanKind G hv)

lemma memberSize (k : Kind) : ((members G k).card:ℤ) =
    (if k = borderId then 1 else 0)+population G k := by
  have u : (∑ i, if tag G i = k then (1:ℤ) else 0) = (members G k).card := by simp [members]
  rw [← u,Fintype.sum_option]
  simp [tag,population,eq_comm]

structure Price where
  ker : ℕ
  plus : ℕ
  minus : ℕ

namespace Price
variable (p : Price)

def base : ℤ := 65*p.ker+129*((p.plus:ℤ)+p.minus)
def slope : ℤ := 16*((p.plus:ℤ)-p.minus)

def due (c n : ℤ) := p.ker*(c*n)+p.plus*rounded c n 1+p.minus*rounded c n (-1)

def row (i : I) := ∑ j ∈ K, Top.mass G i j * ((p.base:ℝ)+p.slope*(joint G).t j)

lemma expand (i : I) : row G p i =
    p.ker*(65*∑ j ∈ K, Top.mass G i j)+p.plus*signed G i 1+p.minus*signed G i (-1) := by
  simp only [row,signed,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold base slope; push_cast; ring

lemma collect (L : Finset I) (a : ∀ i ∈ L, exterior G i) :
    (p.due G.cleans.card L.card:ℝ) ≤ ∑ i ∈ L, row G p i := by
  have h := sum_le_sum (s := L) fun i hi => unsigned G i (a i hi)
  rw [sum_const,nsmul_eq_mul,mul_comm (L.card:ℝ)] at h
  have u := signedSum G L a 1 (by decide)
  have v := signedSum G L a (-1) (by decide)
  norm_num at u v
  simp only [expand,sum_add_distrib,← mul_sum]
  unfold due
  push_cast
  rw [← mul_sum] at h
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _))

end Price

def charges (p : Kind → Price) (P : Histogram) (c : ℤ) :=
  (p borderId).due c 1 + ((P.map fun a => (p a.1).due c a.2).sum)

lemma priceSum (t : G.T 23 = -3) {a b c : ℤ} (q : Three.Census G a b c)
    (p : Kind → Price) (z : p cleanId = ⟨0,0,0⟩) :
    (charges p (table a b c) c:ℝ) ≤ ∑ i, Price.row G (p (tag G i)) i := by
  have pay (k : Kind) (_ : k ∈ ids.toFinset) :
      ((p k).due G.cleans.card (members G k).card:ℝ) ≤ ∑ i ∈ members G k, Price.row G (p (tag G i)) i := by
    have e (i) (hi : i ∈ members G k) : Price.row G (p (tag G i)) i = Price.row G (p k) i := by
      rw [show tag G i = k from (mem_filter.mp hi).2]
    rw [sum_congr rfl e]
    by_cases h : k = cleanId
    · subst k
      simp [z,Price.due]
      exact sum_nonneg fun i _ => by simp [Price.row,Price.base,Price.slope]
    exact Price.collect G (p k) _ fun i hi => outsideClean G i (by
      rw [show tag G i = k from (mem_filter.mp hi).2]; exact h)
  have m (i : I) (_ : i ∈ univ) : tag G i ∈ ids.toFinset := List.mem_toFinset.mpr (covered G t i)
  rw [← sum_fiberwise_of_maps_to m]
  refine le_trans (le_of_eq ?_) (sum_le_sum pay)
  have n : population G borderId = 0 := by
    have e : (univ.filter fun i => kind G i = borderId) = ∅ := by
      ext i
      have h := G.range_low rfl i
      simp [kind,borderId]; omega
    rw [population,e]; simp
  rw [List.sum_toFinset _ (by decide : ids.Nodup)]
  have l := (rep G t q).2
  simp only [ids,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,memberSize,n]
  rw [← l]
  norm_num [charges,table,unitId,cleanId,borderId,count,q.normal0,q.normal2,
    q.normal4,q.normal6,q.low4,q.low6]

end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
