module
public import LeapsInBounds.Proofs.BookRamsey915.GraphScore

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

lemma shares (p : Moments) : ∑ i, share G p i = 49*score G p none := by
  rw [scoreBorder]
  simp only [share,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    constantPart]
  push_cast; ring

lemma energies : ∑ i, energyPart G i = 0 := by
  have a := energy G
  rw [Fintype.sum_option,u0] at a
  change _ + 4*(third G + ∑ i, G.low i * G.loss i) = _ at a
  simp only [energyPart,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,show ∀ i, 4*G.low i*G.loss i=4*(G.low i*G.loss i)
      from fun i => mul_assoc _ _ _]
  push_cast
  linarith only [a]

lemma norms : ∑ i, normPart G i = 0 := by
  have a := norm G
  have z0 : (D G *ᵥ u G) none = 3*z G + ∑ i, G.low i*u G (some i) := by
    rw [mulVec,dotProduct,Fintype.sum_option,show D G none none = 3 by rfl,u0]
    rfl
  change _ = 65*(third G + ∑ i, G.low i * G.loss i) at a
  rw [Fintype.sum_option,Fintype.sum_option,z0,u0,g0] at a
  simp only [normPart,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,show ∀ i, z G*G.low i*u G (some i)=z G*(G.low i*u G (some i))
      from fun i => mul_assoc _ _ _,show ∀ i, 65*G.low i*G.loss i=65*(G.low i*G.loss i)
      from fun i => mul_assoc _ _ _]
  push_cast
  linarith only [a]

lemma cleansRange (h : -G.T 23 ≤ 11) :
    1 ≤ (G.cleans.card:ℤ) ∧ (G.cleans.card:ℤ) ≤ 14 ∧
    3*G.Q 23-G.T 23 ≤ 52+2*G.cleans.card := by
  have a := G.clean_loss_bounds rfl
  obtain ⟨i,x,w⟩ := G.forty_nine_clean rfl
  have b : 0 < G.cleans.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,x,w⟩⟩
  refine ⟨by exact_mod_cast (show 1 ≤ G.cleans.card from b),?_⟩
  unfold cleans at *
  norm_num at a ⊢
  omega

lemma t2Credit (t : G.T 23 = -3) :
    0 ≤ 49*(8000*G.redMass+1982*∑ i, (D G*D G) (some i) (some i)) +
      49*(1982*12-1194000) := by
  have a := (G.forty_nine_three_red rfl t).2.2.2
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  have q : G.Q 23 = 3 := by
    rw [← G.sumSq,← H.total]
    exact sum_congr rfl fun i _ => by rcases H.bit i with x|x <;> rw [x] <;> decide
  change 1194000 ≤ 8000*G.redMass + 1982*(D G*D G).trace at a
  rw [Matrix.trace,Fintype.sum_option] at a
  simp only [Matrix.diag_apply,show (D G*D G) none none = 9+G.Q 23 from g0 G,q] at a
  linarith only [a]

lemma credits (w : Weights) (h : -G.T 23 ≤ 11)
    (red : w.redmin = 0 ∨ G.T 23 = -7) (tr : w.t2 = 0 ∨ G.T 23 = -3) :
    -w.rmax*G.redMass ≤ ∑ i, credit G w i := by
  obtain ⟨lo,hi,low⟩ := cleansRange G h
  have c1 := mul_nonneg (Int.natCast_nonneg w.cleanCap) (sub_nonneg.mpr hi)
  have c2 := mul_nonneg (Int.natCast_nonneg w.cleanLow) (sub_nonneg.mpr low)
  have c3 := mul_nonneg (Int.natCast_nonneg w.cleanPos) (sub_nonneg.mpr lo)
  have r : 0 ≤ (w.redmin:ℤ)*(G.redMass-8) := by
    rcases red with a|a
    · simp [a]
    exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr (G.seven_red a).1)
  have u : 0 ≤ (w.t2:ℤ)*(49*(8000*G.redMass+1982*∑ i, (D G*D G) (some i) (some i))+
      49*(1982*12-1194000)) := by
    rcases tr with a|a
    · simp [a]
    exact mul_nonneg (Int.natCast_nonneg _) (t2Credit G a)
  have cl : (∑ i, clean G i) = 49*G.cleans.card := by simp [clean,mul_comm]
  have db : (∑ i, if G.low i = 2 then (49:ℤ) else 0) = 49*doubles G := by
    simp [doubles,Top.doubles,← sum_filter,mul_comm]
  have ww : (∑ i, G.w i) = 3*(49-G.Q 23) := G.total_mass
  simp only [credit,sum_add_distrib,sum_sub_distrib,← mul_sum,energies,norms,cl,db,ww,
    G.low_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (∑ i, G.red i) = G.redMass from rfl]
  push_cast
  linarith only [c1,c2,c3,r,u]

def payment (w : Weights) : I → ℤ
  | none => 49*score G w.border none
  | some i => score G (w.localPoly (kind G i)) (some i)

theorem graph_lower (w : Weights) (h : -G.T 23 ≤ 11)
    (red : w.redmin = 0 ∨ G.T 23 = -7) (tr : w.t2 = 0 ∨ G.T 23 = -3)
    (deg : ∀ i, allowed (-G.T 23) (doubles G) i →
      (w.localPoly i).h = 0 ∧ (w.localPoly i).i = 0) :
    -w.rmax*G.redMass ≤ (∑ i, bill G w i) + ∑ i, payment G w i := by
  have f := (credits G w h red tr).trans (sum_le_sum fun i _ =>
    bill_bound G w i (deg _ (legal G i)).1 (deg _ (legal G i)).2)
  rw [sum_add_distrib,sum_add_distrib,shares] at f
  rw [Fintype.sum_option (payment G w)]
  simp only [payment]
  linarith only [f]

def pairCap (c : Ceilings) (i j : Kind) :=
  if before i j then c.pair i j else c.pair j i

lemma pairSymm (c : Ceilings) (i j : Kind) : pairCap c i j = pairCap c j i := by
  unfold pairCap before
  by_cases a : i = j
  · subst j; rfl
  have b : i.x ≠ j.x ∨ i.r ≠ j.r := by
    by_contra! h
    exact a (by cases i; cases j; simp_all)
  split_ifs <;> first | rfl | omega

def upperCost (c : Ceilings) :=
  ∑ i, (2*c.vtx (kind G i) + ∑ j ∈ J i, pairCap c (kind G i) (kind G j))

lemma edge_bound {w : Weights} {c : Ceilings}
    (a : verify w (-G.T 23) (doubles G) c = true) (i j : V) (ne : i ≠ j) :
    edge w (kind G i) (kind G j) (G.A i j) (G.E i j) (H G (some i) (some j)) ≤
      pairCap c (kind G i) (kind G j) := by
  have ord (x y : V) (xy : x ≠ y) (le : before (kind G x) (kind G y)) :
      edge w (kind G x) (kind G y) (G.A x y) (G.E x y) (H G (some x) (some y)) ≤
        c.pair (kind G x) (kind G y) := by
    have d := capPair G y x
    rw [G.E_symm y x] at d
    have r := validLine G y x xy.symm
    rw [G.symm y x,G.E_symm y x,show H G (some y) (some x) = H G (some x) (some y)
      from Five.symDB G _ _] at r
    exact edge_ok a (legal G x) (legal G y) le (G.zero_one x y)
      ⟨G.E_nonneg _ _,le_min (capPair G x y) d⟩ (admissiblePair G x y xy)
        (validLine G x y xy) r
  unfold pairCap
  split
  next b => exact ord i j ne b
  next b =>
    have t := ord j i ne.symm (by unfold before at *; omega)
    rw [G.symm j i,G.E_symm j i,show H G (some j) (some i) = H G (some i) (some j)
      from Five.symDB G _ _,edge,add_comm] at t
    exact t

theorem graph_upper {w : Weights} {c : Ceilings}
    (a : verify w (-G.T 23) (doubles G) c = true) :
    2*(∑ i, bill G w i) ≤ upperCost G c := by
  have vt (i : V) (_ : i ∈ univ) := vertex_ok a (legal G i) (lossBounds G i)
    (R := G.red i) (by
      have n : 0 ≤ G.red i ∧ G.red i ≤ G.w i := G.row_bound i i
      rw [twiceR]
      exact ⟨n.1,n.2,(G.allCaps i i).2.1⟩)
  let f (i j : V) := directed w (kind G i) (kind G j) (G.A i j) (G.E i j) (H G (some i) (some j))
  have b (i j : V) (ne : i ≠ j) :
      f i j + f j i ≤ pairCap c (kind G i) (kind G j) := by
    unfold f
    rw [G.symm j i,G.E_symm j i,show H G (some j) (some i) = H G (some i) (some j)
      from Five.symDB G _ _]
    exact edge_bound G a i j ne
  have d := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := J i) fun j hj => b i j (ne_of_mem_erase hj).symm
  have flip : (∑ i, ∑ j ∈ J i, f j i) = ∑ i, ∑ j ∈ J i, f i j := by
    simp only [sum_erase_eq_sub (mem_univ _),sum_sub_distrib]
    rw [sum_comm (f := fun i j => f j i)]
  simp only [sum_add_distrib,flip] at d
  simp only [upperCost,bill,sum_add_distrib,← mul_sum]
  unfold f at d
  linarith only [d,sum_le_sum vt]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
