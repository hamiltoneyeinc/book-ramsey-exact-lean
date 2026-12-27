module
public import LeapsInBounds.Proofs.BookRamsey915.RoundProfiles

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Round
open Columns Border Bernstein

set_option maxHeartbeats 5500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

def kinds : List Kind :=
  [⟨0,0⟩,⟨0,1⟩,⟨0,2⟩,⟨0,3⟩,⟨0,4⟩,⟨0,5⟩,⟨0,6⟩,
   ⟨0,7⟩,⟨1,1⟩,⟨1,2⟩,⟨1,3⟩,⟨1,4⟩,⟨1,5⟩,⟨1,6⟩,
   ⟨1,7⟩,⟨2,2⟩,⟨2,3⟩,⟨2,4⟩,⟨2,5⟩,⟨2,6⟩]

lemma off (t : -G.T 23 = 9) (x r : ℤ)
    (a : (x = 0 ∧ r = 7) ∨ (x = 1 ∧ r = 7) ∨ (x = 2 ∧ r = 6)) :
    population G ⟨x,r⟩ = 0 := by
  by_contra v
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (univ.filter fun i => kind G i = ⟨x,r⟩).card by
    unfold population at v; omega)
  have l := legal G i
  rw [t,(mem_filter.mp m).2] at l
  unfold allowed at l; dsimp at l; omega

lemma checks {n : Counts} {h b : ℤ} (t : -G.T 23 = h) (d : doubles G = b)
    (rep : Represents G (n.table h b)) (cut : n.cut h b = total (n.table h b) massSquare-G.internalMass)
    (e5 : n.h5 = population G ⟨1,5⟩) (e6 : n.h6 = population G ⟨1,6⟩) : n.rows h b := by
  rintro rfl rfl
  have one : total (n.table 9 0) (shortage 1) = n.c := by
    norm_num [total,Counts.table,shortage]
  have two : total (n.table 9 0) (shortage 2) = n.c+n.h1 9 0 := by
    norm_num [total,Counts.table,shortage]
  have z : G.T 23 = -9 := by omega
  constructor
  · intro p
    have a := maxRow G rep d 6 1 (e6 ▸ p)
    have v := maxRow G rep d 6 2 (e6 ▸ p)
    rw [one,← cut,z] at a
    rw [two,← cut,z] at v
    omega
  intro p
  have v := maxRow G rep d 5 2 (e5 ▸ p)
  rw [two,← cut,z] at v
  omega

theorem census (t : -G.T 23 = 9 ∨ -G.T 23 = 11) :
    ∃ n : Counts, n.Valid (-G.T 23) (doubles G) ∧ Represents G (n.table (-G.T 23) (doubles G)) ∧
      n.c = G.cleans.card := by
  let h := -G.T 23
  let b := doubles G
  let p := fun x r => population G ⟨x,r⟩
  let n : Counts := ⟨p 0 0,p 0 3,p 0 4,p 0 5,p 0 6,p 0 7,p 1 2,p 1 3,p 1 4,p 1 5,p 1 6,p 1 7,p 2 3,p 2 4,p 2 5,p 2 6⟩
  have all : each 11 1 (fun i => decide (i ∈ kinds)) = true := by decide +kernel
  have v := histogram G (ks := kinds) (by decide +kernel) (by
    intro i hi
    apply of_decide_eq_true (each_ok all i ?_)
    unfold allowed at hi ⊢
    norm_num at hi ⊢
    omega)
  have a := facts G v (by omega)
  obtain ⟨len,loss,db,mass,energy,ev,lo,hi,clean,thin⟩ := a
  norm_num [total,kinds,Kind.v] at len loss db mass energy
  have e2 : n.f2 b = p 2 2 := by unfold Counts.f2 n p b; dsimp; omega
  have e1 : n.h1 h b = p 1 1 := by unfold Counts.h1 n p h b; dsimp; omega
  have l2 : n.l2 h b = p 0 2 := by unfold Counts.l2 n p h b; dsimp; omega
  have l1 : n.l1 h b = p 0 1 := by unfold Counts.l1; rw [l2]; unfold n p h b; dsimp; omega
  have internal : n.internal h b = G.internalMass := by
    unfold Counts.internal Counts.p
    rw [e2,l2]
    unfold n p h b; dsimp
    rcases t with x|x <;> rw [x] at energy ⊢ <;> norm_num at energy ⊢ <;> omega
  have rep : Represents G (n.table h b) := by
    unfold Counts.table
    rw [l1,l2,e1,e2]
    exact v
  have cut : n.cut h b = total (n.table h b) massSquare-G.internalMass := by
    unfold Counts.cut
    rw [internal]
    norm_num [Counts.table,total,massSquare,Counts.p,Counts.y,Counts.f2,Counts.h1]
    ring
  have bound : 0 ≤ n.cut h b := by
    rw [cut]
    exact sub_nonneg.mpr (facts G rep (by omega)).upper
  have deg : (h-3)/2 ≤ h-n.h1 h b-2*n.f2 b := by
    have u := clean_degree G rep
    norm_num [Counts.table,total] at u
    unfold Counts.f2 Counts.h1 h; omega
  have bud : n.budget h b := by
    have y : total (n.table h b) doubleMass = n.y b := by
      norm_num [Counts.table,total,doubleMass,Counts.y,Counts.f2]; ring
    have l : total (n.table h b) normalMass =
        (if h = 9 then 60 else 57)-3*b-n.p h b-n.y b := by
      norm_num [Counts.table,total,normalMass,Counts.l1,Counts.l2,Counts.p,Counts.y]
      unfold h; omega
    unfold Counts.budget
    dsimp only
    rw [cut,← l,← y,l1,e1]
    exact projection G rep
  have up : h = 9 → n.l7 = 0 ∧ n.h7 = 0 ∧ n.f6 = 0 := by
    intro x
    exact ⟨off G x 0 7 (by decide),off G x 1 7 (by decide),off G x 2 6 (by decide)⟩
  refine ⟨n,⟨clean,up,?_,?_,?_,?_,deg,?_⟩,rep,countClean G⟩
  · rw [e2]
    exact ⟨pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _⟩
  · rw [e1]
    exact ⟨pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _⟩
  · rw [l2]
    exact ⟨pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _,pop_nonneg _ _⟩
  · rw [e1]
    exact thin
  · unfold Counts.passes
    rw [l1,internal]
    exact ⟨pop_nonneg _ _,lo,ev,bound,bud,checks G rfl rfl rep cut rfl rfl⟩

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Round
