module
public import LeapsInBounds.Proofs.BookRamsey915.TopVector
public import LeapsInBounds.Proofs.BookRamsey915.Reduction

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top

noncomputable section
open Matrix BasisData
set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def adj := G.borderedAdjacency.map (Int.castRingHom ℝ)
def defic := G.borderedDeficit.map (Int.castRingHom ℝ)
def doubles := univ.filter fun i => G.low i = 2

def joint : BasisData (adj G) (defic G) := by
  apply data
  · ext i j; simp [adj,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  intro i j
  unfold adj
  rw [← Matrix.map_mul]
  norm_num [defic,G.gap6_bordered_equations.1]

lemma comm : adj G * defic G = defic G * adj G := by
  unfold adj defic
  rw [← Matrix.map_mul,← Matrix.map_mul,G.gap6_bordered_equations.2]

lemma nonneg (i j) : 0 ≤ defic G i j := by
  change 0 ≤ (G.borderedDeficit i j : ℝ)
  suffices 0 ≤ G.borderedDeficit i j by exact_mod_cast this
  cases i <;> cases j
  · exact (by decide : (0:ℤ) ≤ 3)
  · rename_i j
    change 0 ≤ G.low j
    have := G.range_low rfl j; omega
  · rename_i i
    change 0 ≤ G.low i
    have := G.range_low rfl i; omega
  rename_i i j
  rw [(G.entries i j).2]
  have nn := G.E_nonneg i j
  have a := G.range_low rfl i
  have b : G.x (2*↑(9:ℕ)+5) i = 0 ∨ G.x (2*↑(9:ℕ)+5) i = -1 ∨ G.x (2*↑(9:ℕ)+5) i = -2 := by
    unfold low at a; omega
  rcases b with x|x|x <;> rw [x] <;> split <;> norm_num <;> omega

lemma aLeft (i : V) : adj G none (some i) = 1 := by
  change ((1:ℤ):ℝ) = 1; norm_num

lemma aRight (i : V) : adj G (some i) none = 1 := by
  change ((1:ℤ):ℝ) = 1; norm_num

lemma off (i j : V) (ne : i ≠ j) : adj G (some i) (some j) = 2*(G.A i j:ℝ)-1 := by
  simp [adj,(G.entries i j).1,ne]

lemma dLeft (i : V) : defic G none (some i) = (G.low i:ℝ) := rfl

lemma rows (v : I → ℝ) (one : v none = 1) (r : ℝ) (ev : Space (defic G) r v) :
    (∑ i, v (some i)) = (adj G *ᵥ v) none + 2 ∧
    (∑ i, (G.low i:ℝ)*v (some i)) = r-3 := by
  have a : adj G none none = -2 := by change ((-2:ℤ):ℝ) = -2; norm_num
  have b : defic G none none = 3 := by change ((3:ℤ):ℝ) = 3; norm_num
  have e := ev none
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,a,b,dLeft,aLeft,one,
    mul_one,one_mul] at e ⊢
  constructor <;> linarith only [e]

lemma atDouble (j : I) (mx : ∀ l, (joint G).k l ≤ (joint G).k j)
    (v : I → ℝ) (one : v none = 1) (pos : ∀ i, 0 ≤ v i)
    (ev : Space (defic G) ((joint G).k j) v)
    (i : V) (d : G.low i = 2) :
    ((adj G *ᵥ v) none + 1)*v (some i) ≤ (adj G *ᵥ v) none + 3 := by
  have p := (joint G).pin none (comm G) (nonneg G) j mx ev one (some i)
    (by rw [dLeft,d]; norm_num)
  have diag : adj G (some i) (some i) = 0 := by
    unfold low at d
    norm_num at d
    norm_num [adj,(G.border_diag i).1,show G.x 23 i = -2 by omega]
  have h (k : V) (_ : k ∈ univ) :
      adj G (some i) (some k)*v (some k) + (if i = k then v (some i) else 0) ≤
        v (some k) := by
    by_cases e : i = k
    · subst k; simp [diag]
    rw [off G i k e,ite_eq_right e,add_zero]
    apply mul_le_of_le_one_left (pos _)
    rcases G.zero_one i k with a|a <;> rw [a] <;> norm_num
  have b := sum_le_sum h
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i)] at b
  have z : (adj G *ᵥ v) (some i) = 1 + ∑ k, adj G (some i) (some k)*v (some k) := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,aRight,one,mul_one]
  linarith only [p,z,b,(rows G v one _ ev).1]

lemma atThree (t : G.T 23 = -3) (v : I → ℝ) (one : v none = 1) (pos : ∀ i, 0 ≤ v i)
    (r : ℝ) (pr : 0 < r) (ev : Space (defic G) r v) :
    2*(r-3) ≤ (adj G *ᵥ v) none + 3 := by
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  obtain ⟨c,x,z⟩ := H.clean
  have q : G.q c = 0 := by have a := H.wt c; unfold low at a; omega
  have e (k) : G.E c k = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := G.E c) (fun u _ => G.E_nonneg c u)).mp z k (mem_univ k)
  have dc (k) : defic G (some c) k = 0 := by
    cases k with
    | none => change ((-G.x _ c:ℤ):ℝ) = 0; rw [x]; norm_num
    | some k => simp only [defic,Matrix.map_apply,(G.entries c k).2,x,e]; simp
  have zero (u : I → ℝ) (h : Space (defic G) r u) : u (some c) = 0 := by
    have a := h (some c)
    simp only [Matrix.mulVec,dotProduct,dc,zero_mul,sum_const_zero] at a
    exact (mul_eq_zero.mp a.symm).resolve_left pr.ne'
  have vz := zero v ev
  have az := zero _ (transport (comm G) ev)
  have h (k : V) (_ : k ∈ univ) :
      adj G (some c) (some k)*v (some k) + 2*((G.low k:ℝ)*v (some k)) ≤ v (some k) := by
    by_cases ne : c = k
    · subst k; simp [vz]
    rw [off G c k ne,← mul_assoc,← add_mul]
    apply mul_le_of_le_one_left (pos _)
    have m := single_le_sum (s := univ) (f := fun i => G.A c i * G.low i)
      (fun i _ => mul_nonneg (G.an _ _) (H.nn _)) (mem_univ k)
    change _ ≤ G.q c at m
    rw [q] at m
    rcases G.zero_one c k with a|a <;> rcases H.bit k with l|l <;>
      rw [a,l] at m ⊢ <;> norm_num
    omega
  have b := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,(rows G v one _ ev).2,(rows G v one _ ev).1] at b
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_option,aRight,one,mul_one] at az
  linarith only [b,az]

end

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Top
