module
public import LeapsInBounds.Proofs.BookRamsey915.ThreeRound

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

structure Roster (i j k : V) : Prop where
  loss : G.T 23 = -3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  lows : (univ.filter fun a => G.low a = 1) = {i,j,k}

namespace Roster
variable {G} {i j k : V} (L : Roster G i j k)
include L

lemma triple : Triple G := ⟨by decide,L.loss,G.clean_exists rfl⟩

lemma bits : G.low i = 1 ∧ G.low j = 1 ∧ G.low k = 1 := by
  have h (a : V) (x : a ∈ ({i,j,k} : Finset V)) : G.low a = 1 :=
    (mem_filter.mp (show a ∈ (univ.filter fun a => G.low a = 1) by rw [L.lows]; exact x)).2
  exact ⟨h i (by simp),h j (by simp),h k (by simp)⟩

lemma swap : Roster G j i k :=
  ⟨L.loss,L.ij.symm,L.jk,L.ik,by rw [L.lows,insert_comm]⟩

lemma rotate : Roster G j k i :=
  ⟨L.loss,L.jk,L.ij.symm,L.ik.symm,by rw [L.lows]; ext; simp; tauto⟩

lemma sum (f : V → ℤ) : (∑ a, G.low a*f a) = f i+f j+f k := by
  have z (a : V) : G.low a*f a = if G.low a = 1 then f a else 0 := by
    rcases L.triple.bit a with x|x <;> simp [x]
  simp only [z,← sum_filter,L.lows,sum_insert (by simp [L.ij,L.ik] : i ∉ ({j,k} : Finset V)),
    sum_insert (by simp [L.jk] : j ∉ ({k} : Finset V)),sum_singleton,add_assoc]

lemma q (a : V) : G.q a = G.A a i+G.A a j+G.A a k := by
  simpa only [BookGraph.q,act,mul_comm (G.low _)] using L.sum (G.A a)

lemma mass (a : V) : G.loss a = G.E a i+G.E a j+G.E a k := by
  simpa only [BookGraph.loss,BookGraph.mass,mul_comm (G.low _)] using L.sum (G.E a)

lemma edges {a b c : ℤ} (e : Three.Census G a b c) :
    G.A i j+G.A i k+G.A j k = a ∧ G.E i j+G.E i k+G.E j k = b := by
  have u := e.degree
  have v := e.internal
  rw [Three.p,L.sum,L.q,L.q,L.q] at u
  rw [internalMass,L.sum,L.mass,L.mass,L.mass] at v
  simp only [G.loopless,Five.zeroE,G.symm j i,G.symm k i,G.symm k j,
    G.E_symm j i,G.E_symm k i,G.E_symm k j] at u v
  omega

def ordered (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (a : ℤ) (i j k : V) :=
  G.A i j = a-2 ∧ G.A i k = 1 ∧ G.A j k = 1 ∧
  G.E j k ≤ G.E i k ∧ (a = 3 → G.E i k ≤ G.E i j)

lemma sort {a b c : ℤ} (e : Three.Census G a b c) :
    ∃ r s t, Roster G r s t ∧ ordered G a r s t := by
  have m := (L.edges e).1
  have n := G.zero_one i j
  have p := G.zero_one i k
  have q := G.zero_one j k
  have u := e.valid.1
  have ex (r s t : V) (R : Roster G r s t)
      (x : G.A r s = a-2) (y : G.A r t = 1) (z : G.A s t = 1)
      (d : a = 3 → G.E r t ≤ G.E r s ∧ G.E s t ≤ G.E r s) :
      ∃ r s t, Roster G r s t ∧ ordered G a r s t := by
    rcases le_total (G.E s t) (G.E r t) with l|l
    · exact ⟨r,s,t,R,x,y,z,l,fun h => (d h).1⟩
    exact ⟨s,r,t,R.swap,(G.symm _ _).trans x,z,y,l,fun h =>
      (d h).2.trans_eq (G.E_symm r s)⟩
  have c1 : G.A i j = a-2 ∧ (a = 3 → G.E i k ≤ G.E i j ∧ G.E j k ≤ G.E i j) ∨
      G.A j k = a-2 ∧ (a = 3 → G.E i j ≤ G.E j k ∧ G.E i k ≤ G.E j k) ∨
      G.A i k = a-2 ∧ (a = 3 → G.E j k ≤ G.E i k ∧ G.E i j ≤ G.E i k) := by omega
  rcases c1 with ⟨x,d⟩|⟨x,d⟩|⟨x,d⟩
  · exact ex i j k L x (by omega) (by omega) d
  · apply ex j k i L.rotate x
    · rw [G.symm]; omega
    · rw [G.symm]; omega
    · rw [G.E_symm j i,G.E_symm k i]; exact d
  · apply ex k i j L.rotate.rotate ((G.symm _ _).trans x)
    · rw [G.symm]; omega
    · omega
    · rw [G.E_symm k j,G.E_symm k i]; exact d

end Roster

theorem roster (t : G.T 23 = -3) {a b c : ℤ} (q : Three.Census G a b c) :
    ∃ i j k, Roster G i j k ∧ Roster.ordered G a i j k := by
  have h : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  have e (i) : G.low i = if G.low i = 1 then 1 else 0 := by
    rcases h.bit i with x|x <;> simp [x]
  have z := h.total
  conv_lhs at z => arg 2; ext i; rw [e i]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at z
  obtain ⟨i,j,k,x,y,w,r⟩ := card_eq_three.mp (show
    (univ.filter fun i => G.low i = 1).card = 3 by omega)
  exact (show Roster G i j k from ⟨t,x,y,w,r⟩).sort q

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
