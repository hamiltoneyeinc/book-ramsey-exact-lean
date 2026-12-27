module
public import LeapsInBounds.Proofs.BookRamsey915.GeneralCost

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

def table (a b c : ℤ) : Histogram :=
  let v := 16-3*a-b-c
  let m := 20-2*a+c-2*v
  [(⟨0,0⟩,c),(⟨0,1⟩,46-c-m-v),(⟨0,2⟩,m),(⟨0,3⟩,v),(⟨1,2⟩,6-2*a),(⟨1,3⟩,2*a-3)]

lemma count (x r : ℤ) : population G ⟨x,r⟩ = Three.count G x (2*r) := by
  unfold population Three.count
  have eq : (univ.filter fun i => kind G i = ⟨x,r⟩) = Three.pop G x (2*r) := by
    ext i
    have := twiceR G i
    simp only [Three.pop,mem_filter,mem_univ,true_and,kind,Kind.mk.injEq] at *
    omega
  rw [eq]

lemma noDouble (t : G.T 23 = -3) : doubles G = 0 := by
  have zero : Top.doubles G = ∅ := by
    ext i
    have := Three.types G t i
    simp only [Top.doubles,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    omega
  simp [doubles,zero]

lemma rep (t : G.T 23 = -3) {a b c : ℤ} (q : Three.Census G a b c) :
    Represents G (table a b c) ∧ c = G.cleans.card := by
  let ks : List Kind := [⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨1,2⟩,⟨1,3⟩]
  have z : each 3 0 (fun i => decide (i ∈ ks)) = true := by decide +kernel
  have m := histogram G (ks := ks) (by decide +kernel) (by
    intro i hi
    rw [t,noDouble G t] at hi
    exact of_decide_eq_true (each_ok z i hi))
  norm_num [ks,count,q.low4,q.low6,q.normal0,q.normal2,q.normal4,q.normal6] at m
  exact ⟨m,by rw [← countClean,count]; norm_num [q.normal0]⟩

def exceptional (a b c : ℤ) : Prop :=
  (a = 2 ∧ b = 2 ∧ 2 ≤ c ∧ c ≤ 4) ∨ (a = 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧ 2 ≤ c ∧ c ≤ 3)

instance (a b c : ℤ) : Decidable (exceptional a b c) := by unfold exceptional; infer_instance

def sweep (p : ℤ → ℤ → ℤ → Bool) :=
  through 3 fun a => through 3 fun b => through 10 fun c =>
    !decide ((a = 2 ∨ a = 3) ∧ b ≤ a ∧ 1 ≤ c ∧ c ≤ 16-3*a-b ∧ (a = 2 → b = 0 → 2 ≤ c)) ||
      p a b c

lemma sweep_ok {a b c : ℤ} (v : Three.admissible a b c) {p : ℤ → ℤ → ℤ → Bool}
    (h : sweep p = true) : p a b c = true := by
  unfold Three.admissible at v
  have x := through_ok h a (by omega) (by omega)
  have y := through_ok x b (by omega) (by omega)
  have z := through_ok y c (by omega) (by omega)
  exact Round.accept z (by omega)

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
