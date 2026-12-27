module
public import LeapsInBounds.Proofs.BookRamsey915.Spectrum

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 1200000
variable {m : ℕ} (G : BookGraph (4*m+13) m (m+6))
local notation "V" => Fin (4*m+13)
local notation "p" => (2*(m : ℤ)+5)
local notation "vN" => (4*(m : ℤ)+13)

def low (i : V) := -G.x p i
def act (f : V → ℤ) (i : V) := ∑ j, G.A i j * f j
def mass (f : V → ℤ) (i : V) := ∑ j, G.E i j * f j
def q := G.act G.low
def loss := G.mass G.low
def seen (i j : V) := G.act (G.E i) j
def red (i : V) := G.seen i i

lemma an (i j : V) : 0 ≤ G.A i j := by have := G.zero_one i j; omega

lemma av (f : V → ℤ) (h : ∀ i, 0 ≤ f i) (i : V) :
    0 ≤ G.act f i ∧ G.act f i ≤ ∑ j, f j :=
  ⟨sum_nonneg fun j _ => mul_nonneg (G.an _ _) (h j),
   sum_le_sum fun j _ => mul_le_of_le_one_left (h j) (by have := G.zero_one i j; omega)⟩

lemma swap (f g : V → ℤ) : ∑ i, f i * G.act g i = ∑ i, g i * G.act f i := by
  simp only [act,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring

lemma sat {f g : V → ℤ} (le : ∀ i, f i ≤ g i) (eq : ∑ i, g i ≤ ∑ i, f i)
    (j : V) : f j = g j := by
  have a := single_le_sum (s := univ) (f := fun i => g i - f i)
    (fun i _ => sub_nonneg.mpr (le i)) (mem_univ j)
  rw [sum_sub_distrib] at a
  have := le j
  omega

lemma constants :
    G.bC p = m+4 ∧ G.aC p = 5 ∧ G.hC p = m+1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

lemma degree (i : V) : G.deg i = p-G.low i := by unfold low x; ring
lemma low_sum : ∑ i, G.low i = -G.T p := by simp [low,T]
lemma count_eq (i : V) : G.q i = -G.S p i := by simp [q,act,low,S]
lemma loss_eq (i : V) : G.loss i = -G.R p i := by simp [loss,mass,low,R]

lemma row (i : V) : G.w i = 3+G.T p+3*G.low i-G.low i^2+2*G.q i := by
  rw [G.compass_row p,(G.constants).2.2.2.1,(G.constants).2.2.2.2,G.count_eq]
  unfold low
  ring

lemma twice (f : V → ℤ) (a : ℤ) (hf : ∀ j, f j ≠ 0 → G.low j = a) (i : V) :
    G.act (G.act f) i = (m+4-G.low i-a)*(∑ j, f j) -
      (5-G.low i-a)*G.act f i + (m+1+G.low i)*f i - G.mass f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.low i-a)*f j - (5-G.low i-a)*(G.A i j*f j) +
      (if i = j then (m+1+G.low i)*f j else 0) - G.E i j*f j := by
    by_cases h : f j = 0
    · simp [h]
    rw [← hf j h,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1]
    unfold low
    split_ifs <;> ring
  have e : G.act (G.act f) i = ∑ j, G.A2 i j * f j := by
    simp only [act,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,
    act,mass]

lemma cross (i j : V) (x : G.low i = 1) (y : G.low j = 0) :
    G.seen j i = G.seen i j + G.q j - G.q i + 3*G.A i j + G.E i j - 2 := by
  have ne : i ≠ j := by rintro rfl; omega
  have a := G.commutator_eq p i j
  have h : G.x p i = -1 := by unfold low at x; omega
  have u : G.x p j = 0 := by unfold low at y; omega
  rw [sum_sub_distrib,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1,
    h,u,ite_eq_right ne] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  rw [G.count_eq,G.count_eq,G.symm i j,G.E_symm i j]
  unfold seen act
  linarith only [a]

lemma row_bound (i j : V) : 0 ≤ G.seen i j ∧ G.seen i j ≤ G.w i :=
  G.av (G.E i) (G.E_nonneg i) j

lemma color (odd : Odd m) (i : V) : G.red i % 2 = 0 :=
  (G.gap6_odd_deficit_parity odd i).2.1

structure Triple (G : BookGraph (4*m+13) m (m+6)) : Prop where
  size : m = 7 ∨ m = 9 ∨ m = 11
  three : G.T p = -3
  clean : ∃ c, G.x p c = 0 ∧ G.w c = 0

namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

lemma odd : Odd m := by rcases H.size with h|h|h <;> rw [h] <;> decide

lemma bit (i : V) : G.low i = 0 ∨ G.low i = 1 := by
  have size := H.size
  have := G.three_two_degrees (by omega) H.three i
  unfold low; omega

lemma nn (i : V) : 0 ≤ G.low i := by have := H.bit i; omega

lemma total : ∑ i, G.low i = 3 := by rw [G.low_sum,H.three]; decide

lemma wt (i : V) : G.w i = 2*G.low i + 2*G.q i := by
  rw [G.row,H.three]
  rcases H.bit i with h|h <;> rw [h] <;> ring

lemma count (i : V) : 0 ≤ G.q i ∧ G.q i ≤ 3 := by
  have h := G.av G.low H.nn i
  rw [H.total] at h
  exact h

lemma misses (i j : V) (y : G.low j = 1) : G.q i ≤ 2+G.A i j := by
  have t := single_le_sum (s := univ) (f := fun k => G.low k - G.A i k*G.low k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (H.nn k)
      (by have := G.zero_one i k; omega))) (mem_univ j)
  rw [sum_sub_distrib,H.total,y,mul_one] at t
  change _ ≤ 3-G.q i at t
  omega

lemma loss_nonneg (i : V) : 0 ≤ G.loss i :=
  sum_nonneg (s := univ) fun j _ => mul_nonneg (G.E_nonneg i j) (H.nn j)

lemma part (i j : V) (x : G.low i = 1) : G.E i j ≤ G.loss j := by
  have a := single_le_sum (s := univ) (f := fun k => G.E j k*G.low k)
    (fun k _ => mul_nonneg (G.E_nonneg j k) (H.nn k)) (mem_univ i)
  rw [x,mul_one,G.E_symm j i] at a
  exact a

lemma internal (i : V) (x : G.low i = 1) : G.loss i ≤ G.q i := by
  obtain ⟨c,u,v⟩ := H.clean
  have t := (G.three_clean_internal H.size H.three c u v).1 i (by unfold low at x; omega)
  rw [G.loss_eq,G.count_eq]; omega

lemma supported (i : V) (h : G.loss i ≠ 0) :
    ∃ k, G.low k = 1 ∧ 0 < G.E k i := by
  obtain ⟨k,_,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, G.E i j * G.low j) ≠ 0 from h)
  rcases H.bit k with u|u
  · simp [u] at e
  rw [u,mul_one,G.E_symm] at e
  exact ⟨k,u,by have := G.E_nonneg k i; omega⟩

end Triple

structure Independent (G : BookGraph (4*m+13) m (m+6)) : Prop extends Triple G where
  isolated : ∀ i, G.low i = 1 → G.q i = 0

namespace Independent
variable {G : BookGraph (4*m+13) m (m+6)} (H : Independent G)
include H

lemma base (i : V) (x : G.low i = 1) :
    G.w i = 2 ∧ G.loss i = 0 ∧ ∀ j, G.A i j + G.low j ≤ 1 := by
  have := H.isolated i x
  have := H.toTriple.wt i
  have := H.toTriple.internal i x
  have := H.toTriple.loss_nonneg i
  refine ⟨by omega,by omega,fun j => ?_⟩
  have t := single_le_sum (s := univ) (f := fun k => G.A i k*G.low k)
    (fun k _ => mul_nonneg (G.an _ _) (H.toTriple.nn k)) (mem_univ j)
  change _ ≤ G.q i at t
  rcases G.zero_one i j with u|u <;> rw [u] at t ⊢ <;> have := H.toTriple.bit j <;> omega

lemma crossing (i j : V) (x : G.low i = 1) (y : G.low j = 0) (a : G.A i j = 1) :
    G.seen i j + G.E i j + G.loss j + 1 ≤ G.q j := by
  have t (k : V) (_ : k ∈ univ) :
      G.A i k * G.E j k + G.E j k * G.low k ≤ G.E j k := by
    linarith only [mul_le_mul_of_nonneg_left ((H.base i x).2.2 k) (G.E_nonneg j k)]
  have b := sum_le_sum t
  rw [sum_add_distrib] at b
  change G.seen j i + G.loss j ≤ G.w j at b
  have := H.toTriple.wt j
  have := G.cross i j x y
  have := H.isolated i x
  omega

lemma positive (j : V) (l : 0 < G.loss j) :
    G.low j = 0 ∧ G.loss j = 1 ∧ 2 ≤ G.q j := by
  have y := (H.toTriple.bit j).resolve_right (fun x => by have := (H.base j x).2.1; omega)
  have w := H.toTriple.wt j
  obtain ⟨k,x,e⟩ := H.toTriple.supported j (by omega)
  have a : G.E k j ≤ G.w j := by
    rw [G.E_symm]
    exact single_le_sum (s := univ) (f := G.E j) (fun u _ => G.E_nonneg j u) (mem_univ k)
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, G.A j i*G.low i) ≠ 0 by change G.q j ≠ 0; omega)
  have z := H.toTriple.bit i
  have b := G.zero_one j i
  have ai : G.A i j = 1 := by rw [G.symm]; rcases b with u|u <;> simp [u] at nz ⊢
  have xi : G.low i = 1 := z.resolve_left (by intro h; simp [h] at nz)
  have t := H.crossing i j xi y ai
  have := G.E_nonneg i j
  have := (G.row_bound i j).1
  have := H.toTriple.misses j k x
  rw [G.symm j k] at this
  have u := H.crossing k j x y
  have := G.zero_one k j
  have := (G.row_bound k j).1
  omega

lemma unit (i j : V) (x : G.low i = 1) :
    G.E i j = 0 ∨ (G.E i j = 1 ∧ G.low j = 0 ∧ G.loss j = 1 ∧ 2 ≤ G.q j) := by
  have := H.toTriple.part i j x
  have := G.E_nonneg i j
  by_cases z : G.E i j = 0
  · exact .inl z
  have := H.positive j (by omega)
  omega

-- The two expressions count the same cut from opposite sides.
lemma cuts (i : V) (x : G.low i = 1) :
    (∑ j, G.A i j * (G.w j - G.seen j i)) = 3*G.red i ∧
    (∑ j, (1-G.A i j) * G.seen j i) = 3*G.red i := by
  have sq : G.Q p = 3 := by
    have e (k) : G.x p k ^ 2 = G.low k := by
      have := H.toTriple.bit k
      unfold low at *
      rcases this with z|z <;> nlinarith
    simp only [Q,e,H.toTriple.total]
  have e (j) : G.E i j ^ 2 = G.E i j := by
    have := H.unit i j x
    rcases this with t|⟨t,_⟩ <;> rw [t] <;> decide
  have z : G.x p i = -1 := by unfold low at x; omega
  have cut := (G.gap6_neighborhood_cut i).2.2
  simp only [z,sq,H.three,e, (show ∑ j, G.E i j = 2 from (H.base i x).1),
    (H.base i x).1] at cut
  have b (j : V) : (∑ k, G.A i k * G.E k j) = G.seen j i :=
    sum_congr rfl fun k _ => by rw [G.E_symm k j]
  simp only [b] at cut
  have a : ∑ j, G.A i j * (G.w j - G.seen j i) = 3*G.red i := by
    unfold red seen act
    unfold seen act at cut
    linarith only [cut]
  have sum : ∑ j, G.seen j i = ∑ j, G.A i j * G.w j := by
    unfold seen act w
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.E_symm]
  refine ⟨a,?_⟩
  simp only [mul_sub,sum_sub_distrib] at a
  simp only [sub_mul,one_mul,sum_sub_distrib,sum]
  exact a

lemma full (i : V) (x : G.low i = 1) : G.red i = 2 := by
  have r : 0 ≤ G.red i ∧ G.red i ≤ G.w i := G.row_bound i i
  have par := G.color H.toTriple.odd i
  have w := (H.base i x).1
  by_contra z
  have rz : G.red i = 0 := by omega
  obtain ⟨j,_,e⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, G.E i j) ≠ 0 by
    change G.w i ≠ 0; omega)
  obtain ⟨ej,y,_,qj⟩ := (H.unit i j x).resolve_left e
  have t := single_le_sum (s := univ) (f := fun k => G.A i k * G.E i k)
    (fun k _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
  change _ ≤ G.red i at t
  rw [ej,mul_one] at t
  have a : G.A i j = 0 := by have := G.an i j; omega
  have v := single_le_sum (s := univ) (f := fun k => (1-G.A i k) * G.seen k i)
    (fun k _ => mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1) (mem_univ j)
  rw [(H.cuts i x).2,a,sub_zero,one_mul] at v
  have := G.cross i j x y
  have := H.isolated i x
  have := (G.row_bound i j).1
  omega

lemma top (i j : V) (x : G.low i = 1) (e : G.E i j ≠ 0) :
    G.low j = 0 ∧ G.loss j = 1 ∧ G.q j = 3 ∧ G.seen i j = 0 ∧ G.A i j = 1 := by
  obtain ⟨ej,y,l,_⟩ := (H.unit i j x).resolve_left e
  have a := sat (f := fun k => G.A i k*G.E i k) (g := G.E i)
    (fun k => mul_le_of_le_one_left (G.E_nonneg i k) (by have := G.zero_one i k; omega))
    (show G.w i ≤ G.red i by rw [(H.base i x).1,H.full i x]) j
  rw [ej,mul_one] at a
  have := H.crossing i j x y a
  have := H.toTriple.count j
  have := (G.row_bound i j).1
  omega

lemma triple (j : V) (l : 0 < G.loss j) :
    G.low j = 0 ∧ G.loss j = 1 ∧ G.q j = 3 ∧ ∀ i, G.low i = 1 → G.A i j = 1 := by
  obtain ⟨k,x,e⟩ := H.toTriple.supported j (by omega)
  obtain ⟨y,v,a,_⟩ := H.top k j x e.ne'
  refine ⟨y,v,a,fun i z => ?_⟩
  have t := H.toTriple.misses j i z
  rw [G.symm j i] at t
  have := G.zero_one i j; omega

lemma all_seen (i j : V) (x : G.low i = 1) (y : G.low j = 1) : G.seen j i = 2 := by
  rw [← (H.base j y).1]
  unfold seen act w
  refine sum_congr rfl fun k _ => ?_
  by_cases z : G.E j k = 0
  · rw [z,mul_zero]
  have := H.toTriple.part j k y
  have := G.E_nonneg j k
  rw [(H.triple k (by omega)).2.2.2 i x,one_mul]

lemma total_loss : ∑ j, G.loss j = 6 := by
  have e (i) : ∑ j, G.E j i*G.low i = 2*G.low i := by
    simp_rw [fun j => G.E_symm j i,← sum_mul]
    change G.w i * G.low i = _
    rcases H.toTriple.bit i with x|x
    · simp [x]
    rw [(H.base i x).1]
  unfold loss mass
  rw [sum_comm]
  simp only [e,← mul_sum,H.toTriple.total]
  decide

lemma balance (i j : V) (x : G.low i = 1) (y : G.low j = 0) :
    G.seen j i = G.A i j * (G.w j-G.loss j) := by
  have r := H.cuts i x
  rw [H.full i x] at r
  rcases G.zero_one i j with u|u
  · have pt (k : V) : 2*G.low k ≤ (1-G.A i k)*G.seen k i := by
      rcases H.toTriple.bit k with a|a
      · rw [a,mul_zero]
        exact mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1
      have b := (H.base i x).2.2 k
      rw [H.all_seen i k x a]
      omega
    have e := sat pt (by rw [r.2,← mul_sum,H.toTriple.total]; decide) j
    rw [u,y] at e
    simpa [u] using e.symm
  have pt (k : V) : G.loss k ≤ G.A i k*(G.w k-G.seen k i) := by
    by_cases z : G.loss k = 0
    · rw [z]; exact mul_nonneg (G.an _ _) (sub_nonneg.mpr (G.row_bound k i).2)
    have a := (H.triple k (by have := H.toTriple.loss_nonneg k; omega)).2.2.2 i x
    rw [a,one_mul]
    have p1 (t : V) (_ : t ∈ univ) :
        G.E k t*G.low t ≤ G.E k t-G.A i t*G.E k t := by
      linarith only [mul_le_mul_of_nonneg_left ((H.base i x).2.2 t) (G.E_nonneg k t)]
    have b := sum_le_sum p1
    rw [sum_sub_distrib] at b
    exact b
  have e := sat pt (by rw [r.1,H.total_loss]; decide) j
  rw [u,one_mul] at e ⊢
  omega

lemma profile (i j : V) (x : G.low i = 1) :
    G.seen i j ^ 2 = G.seen i j + G.q j ^ 2 - 3*G.q j + 2 - 2*G.loss j ∧
    (G.q j = 3 → G.loss j = 0 → G.seen i j = 2) := by
  rcases H.toTriple.bit j with y|y
  · have u := G.cross i j x y
    rw [H.balance i j x y,H.isolated i x,H.toTriple.wt j,y] at u
    have := H.toTriple.count j
    have := G.row_bound i j
    have := (H.base i x).1
    have z := H.toTriple.loss_nonneg j
    rcases lt_or_eq_of_le z with l|l
    · obtain ⟨_,el,t,b⟩ := H.triple j l
      rw [b i x,t,el] at u
      rw [t,el]
      have := H.unit i j x
      have : G.seen i j = 0 ∨ G.seen i j = 1 := by omega
      rcases this with e|e <;> rw [e] <;> norm_num
    have e : G.E i j = 0 := by have := H.unit i j x; omega
    rw [← l,e] at u
    rw [← l]
    have a := H.toTriple.misses j i x
    rw [G.symm j i] at a
    have := G.zero_one i j
    have b : G.q j = 0 → G.A i j = 0 := by
      have p1 := single_le_sum (s := univ) (f := fun k => G.A j k * G.low k)
        (fun k _ => mul_nonneg (G.an _ _) (H.toTriple.nn k)) (mem_univ i)
      rw [x,mul_one,G.symm j i] at p1
      change _ ≤ G.q j at p1
      omega
    rcases G.zero_one i j with v|v <;> rw [v] at u
    · rw [show G.seen i j = 2-G.q j by omega]
      exact ⟨by ring,by omega⟩
    rw [show G.seen i j = G.q j-1 by omega]
    exact ⟨by ring,by omega⟩
  rw [H.all_seen j i y x,H.isolated j y,(H.base j y).2.1]
  norm_num

lemma moments : (∑ j, G.q j) = 6*m+12 ∧ (∑ j, G.q j^2) = 12*m+24 := by
  have a := G.swap G.low (fun _ => 1)
  have f (i) : G.low i * G.act (fun _ => 1) i = (p-1)*G.low i := by
    have d : G.act (fun _ => 1) i = G.deg i := by simp [act,deg]
    rw [d,G.degree]
    rcases H.toTriple.bit i with x|x <;> rw [x] <;> ring
  simp only [f,← mul_sum,H.toTriple.total,one_mul] at a
  change _ = ∑ j, G.q j at a
  have b := G.swap G.low G.q
  have g (i) : G.low i * G.act G.q i = (4*m+8 : ℤ)*G.low i := by
    rcases H.toTriple.bit i with x|x
    · simp [x]
    have h := G.twice G.low 1 (fun j nz => (H.toTriple.bit j).resolve_left nz) i
    change G.act G.q i = _ - _ * G.q i + _ - G.loss i at h
    rw [H.toTriple.total,x,H.isolated i x,(H.base i x).2.1] at h
    rw [h,x]; ring
  simp only [g,← mul_sum,H.toTriple.total] at b
  change _ = ∑ j, G.q j * G.q j at b
  simp only [pow_two]
  constructor <;> omega

-- Counting walks of length two from the two ends of a deficit row
-- determines the deficit between those ends.
lemma between (i : V) (x : G.low i = 1) :
    ∑ j, G.E i j * G.mass (G.E i) j = 6 := by
  have f (j : V) : G.E i j ≠ 0 → G.low j = 0 := fun nz => (H.top i j x nz).1
  have w : ∑ j, G.E i j = 2 := (H.base i x).1
  have a := G.swap (G.E i) (fun _ => 1)
  have d (j) : G.E i j * G.act (fun _ => 1) j = p*G.E i j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have h : G.act (fun _ => 1) j = G.deg j := by simp [act,deg]
    rw [h,G.degree,f j z]; ring
  simp only [d,← mul_sum,w,one_mul] at a
  change _ = ∑ j, G.seen i j at a
  have c := sum_congr (s₁ := univ) rfl fun j _ => (H.profile i j x).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,H.moments.1,H.moments.2,
    H.total_loss,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
  have b := G.swap (G.E i) (G.act (G.E i))
  have g (j) : G.E i j * G.act (G.act (G.E i)) j =
      (3*m+9 : ℤ)*G.E i j - G.E i j * G.mass (G.E i) j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have u := (H.top i j x z).2.2.2.1
    change G.act (G.E i) j = 0 at u
    rw [G.twice _ 0 f,w,f j z,u,((H.unit i j x).resolve_left z).1]; ring
  simp only [g,sum_sub_distrib,← mul_sum,w] at b
  simp only [pow_two,seen] at a c
  omega

lemma cap (j : V) (l : 0 < G.loss j) :
    G.mass G.loss j ≤ 3 := by
  obtain ⟨c,u,v⟩ := H.clean
  have z (k) (a : 0 < G.loss k) : G.A c k = 1 := by
    obtain ⟨b,x,e⟩ := H.toTriple.supported k (by omega)
    have h := G.clean_neighbourhood c u v b
    rw [show G.x p b = -1 by unfold low at x; omega,(H.base b x).1,
      ((G.three_clean_internal H.size H.three c u v).1 b
        (by unfold low at x; omega)).1] at h
    have eq := sat (f := fun t => G.A c t * G.E b t) (g := G.E b)
      (fun t => mul_le_of_le_one_left (G.E_nonneg b t) (by have := G.zero_one c t; omega))
      (show G.w b ≤ ∑ t, G.A c t * G.E b t by rw [(H.base b x).1]; linarith only [h]) k
    rcases G.zero_one c k with a|a
    · rw [a,zero_mul] at eq; omega
    exact a
  obtain ⟨y,_,qj,_⟩ := H.triple j l
  have a := (G.clean_normal_capacity c u v j (by unfold low at y; omega)).1
  have b := H.toTriple.wt j
  have t (k : V) (_ : k ∈ univ) : G.E j k * G.loss k ≤ G.A c k * G.E j k := by
    by_cases d : G.loss k = 0
    · rw [d,mul_zero]; exact mul_nonneg (G.an _ _) (G.E_nonneg _ _)
    have p1 : 0 < G.loss k := by have := H.toTriple.loss_nonneg k; omega
    rw [z k p1,(H.triple k p1).2.1,mul_one,one_mul]
  exact (sum_le_sum t).trans (by omega)

lemma impossible : False := by
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.low i ≠ 0 by
    rw [H.toTriple.total]; decide)
  have x := (H.toTriple.bit i).resolve_left nz
  have ub (j : V) : G.mass (G.E i) j ≤ G.mass G.loss j :=
    sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_left (H.toTriple.part i k x) (G.E_nonneg j k)
  have pt (j) : G.E i j * G.mass (G.E i) j ≤ 3 * G.E i j := by
    by_cases e : G.E i j = 0
    · simp [e]
    have h := H.cap j (by have := (H.top i j x e).2.1; omega)
    have := ub j
    rw [((H.unit i j x).resolve_left e).1]; omega
  obtain ⟨j,_,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ j, G.E i j) ≠ 0 by change G.w i ≠ 0; rw [(H.base i x).1]; decide)
  have v := sat pt (by rw [← mul_sum,H.between i x]
                       change 3 * G.w i ≤ 6
                       rw [(H.base i x).1]; decide) j
  rw [((H.unit i j x).resolve_left e).1] at v
  obtain ⟨y,l,qj,_,_⟩ := H.top i j x e
  have mx := H.cap j (by omega)
  have eq (k : V) (hk : G.E j k ≠ 0) : G.loss k = G.E i k := by
    have t := sat (f := fun r => G.E j r * G.E i r) (g := fun r => G.E j r * G.loss r)
      (fun r => mul_le_mul_of_nonneg_left (H.toTriple.part i r x) (G.E_nonneg j r))
      (show G.mass G.loss j ≤ G.mass (G.E i) j by omega) k
    exact (mul_left_cancel₀ hk t).symm
  have links (k : V) (hk : G.E j k ≠ 0) (yk : G.low k = 0) : G.q k = 3 := by
    by_contra z
    obtain ⟨b,_,nz⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ b, (1-G.A k b)*G.low b) ≠ 0 by
        simp only [sub_mul,one_mul,sum_sub_distrib,H.toTriple.total]
        change 3-G.q k ≠ 0; omega)
    have xb := (H.toTriple.bit b).resolve_left (by intro a; simp [a] at nz)
    have a : G.A b k = 0 := by
      rw [G.symm]; rcases G.zero_one k b with t|t <;> simp [t] at nz ⊢
    have t := H.balance b j xb y
    rw [(H.triple j (by omega)).2.2.2 b xb,one_mul] at t
    have h := sat (f := fun r => G.A b r * G.E j r + G.E j r * G.low r) (g := G.E j)
      (fun r => by linarith only [mul_le_mul_of_nonneg_left ((H.base b xb).2.2 r) (G.E_nonneg j r)])
      (by rw [sum_add_distrib]; change G.w j ≤ G.seen j b + G.loss j; omega) k
    rw [a,yk,zero_mul,mul_zero,add_zero] at h
    exact hk h.symm
  have bits (k : V) (_ : k ∈ univ) :
      G.A j k * G.E j k = G.E j k - G.E j k * G.E i k := by
    by_cases hk : G.E j k = 0
    · simp [hk]
    by_cases u : G.E i k = 0
    · have a : G.seen i k = 2 := by
        rcases H.toTriple.bit k with z|z
        · exact (H.profile i k x).2 (links k hk z) ((eq k hk).trans u)
        exact H.all_seen k i z x
      have t := sat (f := fun r => G.A k r*G.E i r) (g := G.E i)
        (fun r => mul_le_of_le_one_left (G.E_nonneg i r) (by have := G.zero_one k r; omega))
        (show G.w i ≤ G.seen i k by rw [(H.base i x).1,a]) j
      rw [G.symm k j,((H.unit i j x).resolve_left e).1,mul_one] at t
      rw [t,u]; ring
    have t := single_le_sum (s := univ) (f := fun r => G.A k r*G.E i r)
      (fun r _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ j)
    change _ ≤ G.seen i k at t
    rw [G.symm k j,((H.unit i j x).resolve_left e).1,mul_one,(H.top i k x u).2.2.2.1] at t
    rw [show G.A j k = 0 by have := G.an j k; omega,((H.unit i k x).resolve_left u).1]
    ring
  have a := sum_congr (s₁ := univ) rfl bits
  rw [sum_sub_distrib] at a
  change G.red j = G.w j - G.mass (G.E i) j at a
  have := G.color H.toTriple.odd j
  have := H.toTriple.wt j
  omega

end Independent

/-- With loss three the lower degree class cannot be independent. -/
theorem three_low_edge (size : m = 7 ∨ m = 9 ∨ m = 11) (t : G.T p = -3) :
    ∃ i j, G.x p i = -1 ∧ G.x p j = -1 ∧ G.A i j = 1 := by
  by_contra! no
  have iso (i : V) (x : G.low i = 1) : G.q i = 0 := by
    unfold q act
    refine sum_eq_zero fun j _ => ?_
    rcases G.three_two_degrees (by omega) t j with a|a
    · have h := no i j (by unfold low at x; omega) a
      rw [show G.A i j = 0 by have := G.zero_one i j; omega,zero_mul]
    simp [low,a]
  have lowTwo (i : V) (x : G.x p i = -1) : G.w i = 2 := by
    have e : G.low i = 1 := by simp [low,x]
    rw [G.row,t,e,iso i e]; decide
  obtain ⟨c,hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3)
    (G.three_independent_clean size t lowTwo))
  exact Independent.impossible (G := G) ⟨⟨size,t,c,(mem_filter.mp hc).2⟩,iso⟩

def cleans := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0

lemma clean_exists (size : m = 9) :
    ∃ c, G.x p c = 0 ∧ G.w c = 0 := by
  exact G.forty_nine_clean size

lemma total_mass : G.W = 3*(vN-G.Q p) := by
  rw [G.compass_global p,(G.constants).2.2.2.1,(G.constants).2.2.2.2]
  push_cast; ring

lemma range_low (size : m = 9) (i : V) :
    G.low i = 0 ∨ G.low i = 1 ∨ G.low i = 2 := by
  have := And.intro (G.degree_floor_nonsquare (by omega) i) ((G.gap6_odd_reduction (by omega)).1 i).2
  unfold low; omega

lemma offset_sums (size : m = 9) :
    3 ≤ -G.T p ∧ -G.T p ≤ G.Q p ∧ G.Q p ≤ -2*G.T p ∧ G.Q p ≤ vN ∧ G.T p % 2 = 1 := by
  have b (i : V) (_ : i ∈ univ) : -G.x p i ≤ G.x p i ^ 2 ∧ G.x p i ^ 2 ≤ -2*G.x p i := by
    have := G.range_low size i
    unfold low at this
    rcases this with u|u|u <;> constructor <;> nlinarith
  have l := sum_le_sum (s := univ) fun i hi => (b i hi).1
  have r := sum_le_sum (s := univ) fun i hi => (b i hi).2
  rw [sum_neg_distrib] at l
  rw [← mul_sum] at r
  have w : 0 ≤ G.W := sum_nonneg (s := univ) fun i _ => G.w_nonneg i
  rw [G.total_mass] at w
  have t := (G.gap6_odd_reduction (by omega)).2.2
  exact ⟨by omega,l,r,by omega,t.1⟩

lemma row_min (size : m = 9) (c : V) (x : G.x p c = 0) (z : G.w c = 0)
    (i : V) : 2 + 2*(G.A c i * G.low i) - (if i ∈ G.cleans then 2 else 0) ≤ G.w i := by
  have odd : Odd m := by rw [size]; decide
  have ev := (G.gap6_odd_deficit_parity odd i).1
  have nn := G.w_nonneg i
  have h := G.clean_neighbourhood c x z i
  have seen : 0 ≤ ∑ j, G.A c j * G.E i j := (G.row_bound i c).1
  have red := G.zero_one c i
  have main := G.gap6_odd_reduction (by omega)
  simp only [cleans,mem_filter,mem_univ,true_and,low]
  have d := G.range_low size i
  unfold low at d
  rcases d with a|a|a
  · rw [show G.x p i = 0 by omega,neg_zero,mul_zero]
    split <;> omega
  · have xi : G.x p i = -1 := by omega
    have := main.2.2.2.2.1 i xi
    rw [xi] at h ⊢
    split <;> omega
  have xi : G.x p i = -2 := by omega
  have nz : G.w i ≠ 0 := by
    intro w
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E i)
      (fun j _ => G.E_nonneg i j)).mp w
    have t := main.2.2.2.2.2 i xi
    have b : ∑ j, G.E i j^2 = 0 := sum_eq_zero fun j hj => by rw [e j hj]; decide
    have := G.offset_sums size
    omega
  rw [xi] at h ⊢
  split <;> omega

lemma mass_floor (size : m = 9) :
    3 * G.Q p - G.T p ≤ vN + 3 + 2*(G.cleans.card:ℤ) := by
  obtain ⟨c,x,z⟩ := G.clean_exists size
  have t := sum_le_sum (s := univ) fun i _ => G.row_min size c x z i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  change ↑(4*m+13)*2 + 2*G.q c - _ ≤ G.W at t
  have r := G.row c
  rw [show G.low c = 0 by simp [low,x]] at r
  rw [G.total_mass] at t
  omega

lemma tangent (r s t v a : ℤ) (hr : 0 < r)
    (h : t^2 ≤ r*(s*r-4*v)) : 2*a*t + 4*v ≤ (s+a^2)*r := by
  by_contra! e
  nlinarith only [h,sq_nonneg (t-a*r),mul_lt_mul_of_pos_left e hr]

lemma rank_limits (size : m = 9) :
    let r := ((G.borderedDeficit.map (Int.castRingHom ℝ)).rank : ℤ)
    14*(4*vN-2+2*G.T p) + 4*(3-G.Q p-4*G.T p) ≤ (vN+65)*r ∧
    16*(4*vN-2+2*G.T p) + 4*(3-G.Q p-4*G.T p) ≤ (vN+80)*r ∧
    ∀ a : ℕ, a ≤ G.cleans.card →
      ∃ b : ℕ, Even b ∧ b ≤ a ∧ r+2*a ≤ vN+1+b ∧
        (4*(a:ℤ))^2 ≤ ((a:ℤ)-b)*(a*(a+15:ℤ) - (vN+16)*b) := by
  let r := ((G.borderedDeficit.map (Int.castRingHom ℝ)).rank : ℤ)
  obtain ⟨_,_,_,_,cs,block⟩ := G.gap6_kernel_trace (by omega)
  have hr : 0 < r := by
    have := G.offset_sums size
    by_contra! h
    have u : 0 ≤ r := by unfold r; positivity
    have z : r = 0 := by omega
    change _ ≤ r*_ at cs
    rw [z,zero_mul] at cs
    nlinarith [show 0 < 4*vN-2+2*G.T p by omega]
  refine ⟨?_,?_,?_⟩
  · convert tangent _ _ _ _ 7 hr cs using 1 <;> ring
  · convert tangent _ _ _ _ 8 hr cs using 1 <;> ring
  intro a ha
  obtain ⟨C,sub,card⟩ := exists_subset_card_eq ha
  obtain ⟨b,e,s,u,v⟩ := block C fun i hi => (mem_filter.mp (sub hi)).2
  rw [card] at s u v
  exact ⟨b,e,s,by omega,v⟩

set_option maxHeartbeats 2500000 in
lemma numerical (n t q r : ℤ) (c : ℕ)
    (size : n = 49) (range : 3 ≤ t ∧ t ≤ q ∧ q ≤ 2*t ∧ q ≤ n ∧ (-t)%2 = 1)
    (floor : 3*q+t ≤ n+3+2*c)
    (lo : 14*(4*n-2-2*t)+4*(3-q+4*t) ≤ (n+65)*r)
    (hi : 16*(4*n-2-2*t)+4*(3-q+4*t) ≤ (n+80)*r)
    (block : ∀ a : ℕ, a ≤ c → ∃ b : ℕ, Even b ∧ b ≤ a ∧ r+2*a ≤ n+1+b ∧
        (4*(a:ℤ))^2 ≤ ((a:ℤ)-b)*(a*(a+15:ℤ)-(n+16)*b)) :
    (n = 41 ∧ c ≤ 11 ∧ t ≤ 15 ∧ (t ≤ 7 → c ≤ 10)) ∨
    (n = 49 ∧ c ≤ 15 ∧ t ≤ 19 ∧ (t ≤ 11 → c ≤ 14)) := by
  subst n; norm_num at lo hi
  have first : c < 18 := by
    by_contra! u
    obtain ⟨b,ev,l,e,v⟩ := block 18 u
    norm_num at e v
    rw [Nat.even_iff] at ev
    have bmin : 4 ≤ b := by omega
    nlinarith
  have second : c < 16 := by
    by_contra! u
    obtain ⟨b,ev,l,e,v⟩ := block 16 u
    norm_num at e v
    rw [Nat.even_iff] at ev
    have bmin : 4 ≤ b := by omega
    nlinarith
  refine .inr ⟨rfl,by omega,by omega,fun t11 => ?_⟩
  by_contra! u
  obtain ⟨b,ev,l,e,v⟩ := block 15 u
  norm_num at e v
  rw [Nat.even_iff] at ev
  have bmin : 4 ≤ b := by omega
  nlinarith

/-- Upper bounds for the clean set and the odd total degree loss. -/
theorem clean_loss_bounds (size : m = 9) :
    let c := #{i | G.x p i = 0 ∧ G.w i = 0}
    let t := -G.T p
    3 ≤ t ∧ t % 2 = 1 ∧ 3*G.Q p + t ≤ vN+3+2*c ∧
      ((m = 7 ∧ c ≤ 11 ∧ t ≤ 15 ∧ (t ≤ 7 → c ≤ 10)) ∨
       (m = 9 ∧ c ≤ 15 ∧ t ≤ 19 ∧ (t ≤ 11 → c ≤ 14))) := by
  obtain ⟨lo,hi,block⟩ := G.rank_limits size
  have f := G.mass_floor size
  have s := G.offset_sums size
  have b := numerical vN (-G.T p) (G.Q p) _ G.cleans.card
    (by omega) (by omega) (by omega) (by linarith only [lo]) (by linarith only [hi]) block
  unfold cleans at *
  refine ⟨s.1,by omega,by omega,?_⟩
  rcases b with u|u
  · exact .inl ⟨by omega,u.2⟩
  exact .inr ⟨by omega,u.2⟩

lemma missed_weight (size : m = 9) (i j : V) :
    G.q i + (1-G.A i j)*G.low j ≤ -G.T p := by
  have a := single_le_sum (s := univ) (f := fun k => G.low k - G.A i k*G.low k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (by have := G.range_low size k; omega)
      (by have := G.zero_one i k; omega))) (mem_univ j)
  rw [sum_sub_distrib,G.low_sum] at a
  change _ ≤ _ - G.q i at a
  linarith only [a]

lemma endpoint (i j : V) : G.seen j i + G.E i j ≤ G.w j := by
  have a := single_le_sum (s := univ) (f := fun k => G.E j k-G.A i k*G.E j k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg j k)
      (by have := G.zero_one i k; omega))) (mem_univ i)
  rw [G.loopless,zero_mul,sub_zero,G.E_symm j i,sum_sub_distrib] at a
  change G.E i j ≤ G.w j - G.seen j i at a
  omega

lemma cut_flip (i : V) :
    (∑ j, G.A i j*(G.w j - ∑ k, G.A i k*G.E k j)) =
      ∑ j, (1-G.A i j)*G.seen j i := by
  have sum : ∑ j, G.seen j i = ∑ j, G.A i j * G.w j := by
    unfold seen act w
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.E_symm]
  have b (j : V) : (∑ k, G.A i k * G.E k j) = G.seen j i :=
    sum_congr rfl fun k _ => by rw [G.E_symm k j]
  simp only [b,mul_sub,sub_mul,one_mul,sum_sub_distrib,sum]

lemma mixed_second (f : V → ℤ) (i : V) :
    G.act (G.act f) i = (m+4-G.low i)*(∑ j, f j) - (∑ j, G.low j*f j)
      - (5-G.low i)*G.act f i + (∑ j, G.A i j*(G.low j*f j)) +
      (m+1+G.low i)*f i - G.mass f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.low i)*f j - G.low j*f j - (5-G.low i)*(G.A i j*f j) +
      G.A i j*(G.low j*f j) + (if i = j then (m+1+G.low i)*f j else 0) - G.E i j*f j := by
    rw [G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1]
    unfold low
    split_ifs <;> ring
  have e : G.act (G.act f) i = ∑ j, G.A2 i j * f j := by
    simp only [act,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,
    act,mass]

structure Five (G : BookGraph (4*m+13) m (m+6)) (i : V) : Prop where
  size : m = 9
  five : G.T p = -5
  offset : G.low i = 2

namespace Five
variable {G : BookGraph (4*m+13) m (m+6)} {i : Fin (4*m+13)} (H : Five G i)
include H

lemma bounds :
    7 ≤ G.Q p ∧ (m = 7 ∧ G.cleans.card ≤ 10 ∨ m = 9 ∧ G.cleans.card ≤ 14) ∧
    0 < G.loss i := by
  have a := G.clean_loss_bounds H.size
  have t := H.five
  change 3 ≤ -G.T p ∧ _ ∧ _ ∧ _ at a
  unfold cleans
  have b (k) : 0 ≤ G.x p k^2 + G.x p k := by
    have := G.range_low H.size k
    unfold low at this
    rcases this with z|z|z <;> nlinarith
  have q := single_le_sum (s := univ) (f := fun k => G.x p k^2 + G.x p k)
    (fun k _ => b k) (mem_univ i)
  rw [sum_add_distrib] at q
  change _ ≤ G.Q p+G.T p at q
  have xi : G.x p i = -2 := by have := H.offset; unfold low at this; omega
  rw [xi] at q
  have nonneg : 0 ≤ G.U p i + G.S p i := by
    unfold U S
    rw [← sum_add_distrib]
    refine sum_nonneg fun k _ => ?_
    rw [← mul_add]; exact mul_nonneg (G.an _ _) (b k)
  have size := H.size
  have e := G.second_offset_clean_count (by omega)
    (fun k => G.degree_floor_nonsquare (by omega) k) i xi
  rw [G.loss_eq]
  omega

lemma wt (j : V) : (G.low j = 0 → G.w j = 2*G.q j-2) ∧
    (G.low j ≠ 0 → G.w j = 2*G.q j) ∧ G.q j + G.low j ≤ 5 := by
  have b := G.missed_weight H.size j j
  rw [G.loopless,H.five] at b
  rw [G.row,H.five]
  rcases G.range_low H.size j with h|h|h <;> rw [h] at b ⊢ <;> omega

lemma qi : G.w i = 2*G.q i ∧ G.q i ≤ 3 := by
  have := H.wt i; have := H.offset; omega

lemma misses (j : V) : G.q j ≤ 3+2*G.A i j := by
  have a := G.missed_weight H.size j i
  rw [H.offset,G.symm j i,H.five] at a
  omega

lemma comm (j : V) (ne : i ≠ j) :
    G.seen j i = G.seen i j + G.q j - G.q i +
      (G.low j-2)*(1-G.low j-(2-G.low j)*G.A i j-G.E i j) := by
  have a := G.commutator_eq p i j
  rw [sum_sub_distrib,G.A2_eq p,(G.constants).1,(G.constants).2.1,(G.constants).2.2.1,
    ite_eq_right ne] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  have xi : G.x p i = -2 := by have := H.offset; unfold low at this; omega
  rw [xi] at a
  rw [G.count_eq,G.count_eq,G.symm i j,G.E_symm i j]
  unfold seen act low
  linarith only [a]

lemma normal (j : V) (y : G.low j = 0) :
    G.E i j ≤ 1 ∧
    G.seen i j + 3*G.E i j ≤ G.q i + G.q j - 4*G.A i j ∧
    G.seen j i = G.seen i j + G.q j - G.q i + 4*G.A i j + 2*G.E i j - 2 := by
  have ne : i ≠ j := by have := H.offset; rintro rfl; omega
  have a := H.comm j ne
  rw [y] at a
  have := (H.wt j).1 y
  have := G.endpoint i j
  have := H.misses j
  have := H.qi
  have := (G.row_bound i j).1
  have := G.zero_one i j
  have := (H.wt j).2.2
  refine ⟨?_,by omega,by omega⟩
  by_contra! h
  have miss : G.q j = 3 ∧ G.A j i = 0 := by rw [G.symm j i]; omega
  have pt (k : V) : G.A j k*G.low k + (if i = k then 2 else 0) ≤ G.low k := by
    by_cases v : i = k
    · subst k; rw [miss.2,H.offset]; simp
    rw [ite_eq_right v,add_zero]
    exact mul_le_of_le_one_left (by have := G.range_low H.size k; omega)
      (by have := G.zero_one j k; omega)
  have eq := sat pt (by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),G.low_sum,H.five]
    change -(-5:ℤ) ≤ G.q j + 2; omega)
  have f (k : V) (_ : k ∈ univ) :
      G.E i k*G.low k ≤ 2*(G.A j k*G.E i k) := by
    by_cases n : i = k
    · subst k; simp [E]
    have z := eq k
    rw [ite_eq_right n,add_zero] at z
    have d := G.range_low H.size k
    rcases G.zero_one j k with u|u <;> rw [u] at z ⊢
    · rw [show G.low k = 0 by omega]; simp
    rw [one_mul,mul_comm (G.E i k)]
    exact mul_le_mul_of_nonneg_right (by omega) (G.E_nonneg _ _)
  have t := sum_le_sum f
  rw [← mul_sum] at t
  change G.loss i ≤ 2*G.seen i j at t
  have := H.bounds.2.2
  omega

lemma two (j : V) (y : G.low j = 2) : G.E i j ≤ 2 := by
  obtain ⟨c,x,z⟩ := G.clean_exists H.size
  have r := G.row c
  rw [H.five,show G.low c = 0 by simp [low,x]] at r
  have t (k) (u : G.low k = 2) : G.A c k = 0 := by
    have b := single_le_sum (s := univ) (f := fun a => G.A c a*G.low a)
      (fun a _ => mul_nonneg (G.an _ _) (by have := G.range_low H.size a; omega)) (mem_univ k)
    change _ ≤ G.q c at b
    rw [u] at b
    have := G.an c k
    omega
  have a := G.clean_neighbourhood c x z i
  rw [t i H.offset,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at a
  have b := single_le_sum (s := univ) (f := fun k => G.E i k - G.A c k*G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg i k)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib,t j y,zero_mul,sub_zero] at b
  change G.E i j ≤ G.w i - _ at b
  have := H.qi; omega

lemma large (j : V) (e : 3 ≤ G.E i j) :
    G.low j = 1 ∧ G.A i j = 1 ∧ G.q j = 4 ∧ G.q i = 3 ∧ G.E i j = 3 ∧ G.seen i j = 0 := by
  have y : G.low j = 1 := by
    rcases G.range_low H.size j with z|z|z
    · have := (H.normal j z).1; omega
    · exact z
    have := H.two j z; omega
  have ne : i ≠ j := by have := H.offset; rintro rfl; omega
  have pair : G.q j ≤ 2+2*G.A i j := by
    have f (k : V) (_ : k ∈ univ) :
        G.A j k*G.low k + (if i = k then 2-2*G.A i j else 0) +
          (if j = k then 1 else 0) ≤ G.low k := by
      by_cases a : i = k
      · subst k; rw [ite_eq_left rfl,ite_eq_right ne.symm,H.offset,G.symm j i]; omega
      by_cases b : j = k
      · subst k; simp [a,y,G.loopless]
      rw [ite_eq_right a,ite_eq_right b,add_zero,add_zero]
      exact mul_le_of_le_one_left (by have := G.range_low H.size k; omega)
        (by have := G.zero_one j k; omega)
    have h := sum_le_sum f
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,G.low_sum,H.five] at h
    change G.q j + _ + _ ≤ _ at h
    omega
  have a := H.comm j ne
  rw [y] at a
  have := H.wt j
  have := G.endpoint i j
  have := H.misses j
  have := H.qi
  have := (G.row_bound i j).1
  have := G.zero_one i j
  omega

lemma close (j : V) (x : G.low j = 1) (qj : G.q j = 4) (k : V)
    (ne : j ≠ k) (y : G.low k ≠ 0) : G.A j k = 1 := by
  have t (r : V) : G.A j r*G.low r + (if j = r then 1 else 0) ≤ G.low r := by
    by_cases h : j = r
    · subst r; simp [x,G.loopless]
    rw [ite_eq_right h,add_zero]
    exact mul_le_of_le_one_left (by have := G.range_low H.size r; omega)
      (by have := G.zero_one j r; omega)
  have a := sat t (by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ j),G.low_sum,H.five]
    change -(-5:ℤ) ≤ G.q j+1; omega) k
  rw [ite_eq_right ne,add_zero] at a
  exact (G.zero_one j k).resolve_left (by intro h; rw [h,zero_mul] at a; exact y a.symm)

lemma spill (j k : V) :
    G.A j k * G.seen i k ≤ 3*G.A j k + G.A j k*G.A k i +
      2*(G.A j k*G.low k) + (if k ∈ G.cleans then 1 else 0) +
      (1-G.A i k)*G.seen k i - (if i = k then G.red i else 0) := by
  have b := G.row_bound i k
  have := H.qi
  by_cases ne : i = k
  · subst k
    unfold red
    rw [G.loopless,ite_eq_left rfl,H.offset]
    rcases G.zero_one j i with u|u <;> rw [u] <;> split <;> omega
  rw [ite_eq_right ne,sub_zero,G.symm k i]
  have z := (G.row_bound k i).1
  have p1 := G.E_nonneg i k
  rcases G.zero_one j k with u|u
  · rw [u]
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  rw [u]
  have w := H.wt k
  have := G.w_nonneg k
  rcases G.range_low H.size k with x|x|x
  · have t := H.normal k x
    have d : k ∈ G.cleans ↔ G.w k = 0 := by
      have y : G.x p k = 0 := by unfold low at x; omega
      simp [cleans,y]
    simp only [d]
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  · have t := H.comm k ne
    rw [x] at t
    rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
  rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega

-- A triple entry would force too many two-step walks from its endpoint.
lemma cap (j : V) : G.E i j ≤ 2 := by
  by_contra! h
  obtain ⟨x,a,qj,qi,e,t⟩ := H.large j h
  have wi : G.w i = 6 := by have := H.qi; omega
  have wj : G.w j = 8 := by have := H.wt j; omega
  have other (k : V) (ne : j ≠ k) : G.E i k ≤ 1 ∧ G.low k * G.E i k = 0 := by
    by_cases y : G.low k = 0
    · exact ⟨(H.normal k y).1,by rw [y,zero_mul]⟩
    have u := single_le_sum (s := univ) (f := fun r => G.A j r * G.E i r)
      (fun r _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)) (mem_univ k)
    change _ ≤ G.seen i j at u
    rw [H.close j x qj k ne y,one_mul,t] at u
    have := G.E_nonneg i k
    rw [show G.E i k = 0 by omega,mul_zero]
    omega
  have sq : ∑ k, G.E i k^2 = 12 := by
    have b (k) (_ : k ∈ univ) :
        G.E i k ^ 2 = G.E i k + (if j = k then 6 else 0) := by
      by_cases ne : j = k
      · subst k; rw [e,ite_eq_left rfl]; decide
      have := (other k ne).1
      have := G.E_nonneg i k
      rw [ite_eq_right ne]
      rcases show G.E i k = 0 ∨ G.E i k = 1 by omega with u|u <;> rw [u] <;> decide
    rw [sum_congr rfl b,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ j)]
    change G.w i + 6 = 12; omega
  have sl : ∑ k, G.low k*G.E i k = 3 := by
    have r (k) (_ : k ∈ univ) : G.low k*G.E i k = if j = k then 3 else 0 := by
      by_cases u : j = k
      · subst k; simp [x,e]
      rw [ite_eq_right u,(other k u).2]
    rw [sum_congr rfl r]; simp
  have dd : G.mass (G.E i) j ≤ 5 := by
    have b (k : V) (_ : k ∈ univ) :
        G.E j k * G.E i k ≤ G.E j k - (if i = k then 3 else 0) := by
      by_cases u : i = k
      · subst k; simp [G.E_symm j i,e,show G.E i i = 0 by simp [E]]
      rw [ite_eq_right u,sub_zero]
      by_cases v : j = k
      · subst k; simp [E]
      exact mul_le_of_le_one_right (G.E_nonneg _ _) (other k v).1
    have r := sum_le_sum b
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i)] at r
    change G.mass (G.E i) j ≤ G.w j-3 at r
    omega
  have lo : 9*m+16 ≤ G.act (G.seen i) j := by
    have p1 : 0 ≤ ∑ k, G.A j k*(G.low k*G.E i k) := sum_nonneg fun k _ =>
      mul_nonneg (G.an _ _) (mul_nonneg (by have := G.range_low H.size k; omega) (G.E_nonneg _ _))
    have r := G.mixed_second (G.E i) j
    rw [x,sl,e,show ∑ k, G.E i k = 6 from wi] at r
    change G.act (G.seen i) j = _ - _ - _*G.seen i j + _ + _ - _ at r
    rw [t] at r
    linarith only [p1,dd,r]
  have ne : j ≠ i := by have := H.offset; rintro rfl; omega
  have cn : G.A2 j i = (m:ℤ)-4 := by
    rw [G.A2_eq p,(G.constants).1,(G.constants).2.1,ite_eq_right ne,G.E_symm j i,
      G.symm j i,e,a,show G.x p i = -2 by have := H.offset; unfold low at this; omega,
      show G.x p j = -1 by unfold low at x; omega]
    ring
  have cut := (G.gap6_neighborhood_cut i).2.2
  rw [G.cut_flip,sq,H.five,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at cut
  have b := sum_le_sum (s := univ) fun k _ => H.spill j k
  have c : ∑ k, (if k ∈ G.cleans then (1:ℤ) else 0) = G.cleans.card := by simp
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,c,sum_ite_eq,ite_eq_left (mem_univ i)] at b
  change G.act (G.seen i) j ≤ 3*G.deg j + G.A2 j i + 2*G.q j + _ + _ - G.red i at b
  rw [G.degree,cn,qj,x] at b
  change 4*_ = _ - _ + _ + _*G.red i + _ - _ - _ at cut
  have bd := H.bounds
  rcases bd.2.1 with h1|h1 <;> linarith only [bd.1,h1.1,h1.2,lo,b,cut]

lemma impossible : False := by
  let f := fun k => if G.low k = 0 then (0:ℤ) else G.E i k
  have sq : (m:ℤ)+1+G.Q p+G.T p ≤ ∑ j, G.E i j^2 := by
    have := H.size
    exact (G.gap6_odd_reduction (by omega)).2.2.2.2.2 i
      (by have := H.offset; unfold low at this; omega)
  have lower : (∑ j, G.E i j^2) ≤ G.w i + ∑ j, f j := by
    unfold w
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have := G.E_nonneg i j
    have := H.cap j
    unfold f
    split
    · rename_i h; have := (H.normal j h).1; nlinarith
    nlinarith
  obtain ⟨c,x,z⟩ := G.clean_exists H.size
  have qc : G.q c = 1 := by
    have r := G.row c
    rw [H.five,show G.low c = 0 by simp [low,x]] at r
    omega
  have ca : G.A c i = 0 := by
    have a := single_le_sum (s := univ) (f := fun k => G.A c k * G.low k)
      (fun k _ => mul_nonneg (G.an _ _) (by have := G.range_low H.size k; omega)) (mem_univ i)
    change _ ≤ G.q c at a
    rw [H.offset] at a
    have := G.an c i; omega
  have v := G.clean_neighbourhood c x z i
  rw [ca,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at v
  have pt (k : V) (_ : k ∈ univ) :
      f k ≤ G.E i k - G.A c k * G.E i k + 2*(G.A c k*G.low k) := by
    have := G.range_low H.size k
    have := H.cap k
    have := G.E_nonneg i k
    unfold f
    rcases G.zero_one c k with u|u <;> rw [u] <;> split <;> omega
  have b := sum_le_sum pt
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum] at b
  change _ ≤ G.w i - _ + 2*G.q c at b
  have := H.bounds.1
  have := H.five
  have := H.size
  have := H.qi
  have wi : G.w i = 6 := by omega
  have sf : ∑ j, f j = 4 := by omega
  have shut (j : V) (ne : i ≠ j) (na : G.A i j = 0) : G.seen j i = 0 := by
    have cut := (G.gap6_neighborhood_cut i).2.2
    rw [G.cut_flip,H.five,show G.x p i = -2 by have := H.offset; unfold low at this; omega] at cut
    have out (k : V) : (if i = k then G.red i else 0) ≤ (1-G.A i k)*G.seen k i := by
      by_cases a : i = k
      · subst k; simp [red,G.loopless]
      rw [ite_eq_right a]
      exact mul_nonneg (by have := G.zero_one i k; omega) (G.row_bound k i).1
    have t := sat out (by
      rw [sum_ite_eq,ite_eq_left (mem_univ i)]
      change 4*_ = _ - _ + _ + _*G.red i + _ - _ - _ at cut
      have size : 7 ≤ (m:ℤ) := by have := H.size; omega
      have q7 := H.bounds.1
      linarith only [cut,q7,lower,wi,sf,size]) j
    simpa [ne,na] using t.symm
  obtain ⟨j,y,e⟩ : ∃ j, G.low j = 0 ∧ G.E i j ≠ 0 := by
    by_contra! h
    have r : ∑ j, f j = G.w i := by
      unfold w
      exact sum_congr rfl fun j _ => by unfold f; split; exact (h j ‹_›).symm; rfl
    omega
  have miss (k : V) (_ : k ∈ univ) : f k ≤ G.A j k * G.E i k +
      2*(G.low k - G.A j k*G.low k) - (if i = k then 4-4*G.A i j else 0) := by
    by_cases ne : i = k
    · subst k
      simp only [f,H.offset,show G.E i i = 0 by simp [E],G.symm j i,ite_true]
      split <;> omega
    rw [ite_eq_right ne,sub_zero]
    have := G.range_low H.size k
    have := H.cap k
    have := G.E_nonneg i k
    unfold f
    rcases G.zero_one j k with u|u <;> rw [u] <;> split <;> omega
  have a := sum_le_sum miss
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,sf,G.low_sum,H.five,
    sum_ite_eq,ite_eq_left (mem_univ i)] at a
  change 4 ≤ G.seen i j + 2*(-(-5)-G.q j) - (4-4*G.A i j) at a
  have u := H.normal j y
  have closed := shut j (by have := H.offset; rintro rfl; omega)
  have := G.endpoint i j
  have := G.E_nonneg i j
  have := (G.row_bound j i).1
  have := H.wt j
  have := H.misses j
  have := G.zero_one i j
  have := (G.row_bound i j).1
  omega

end Five

/-- At loss five no vertex can have the second degree offset. -/
theorem five_two_degrees (size : m = 9) (t : G.T p = -5) (i : V) :
    G.x p i = -1 ∨ G.x p i = 0 := by
  have a := G.range_low size i
  have ne : G.low i ≠ 2 := fun h => Five.impossible (G := G) (i := i) ⟨size,t,h⟩
  unfold low at *
  omega

def thin := univ.filter fun i => G.x p i = -1 ∧ G.w i = 2
def signSum (i : Option V) := ∑ c ∈ G.cleans, G.borderedAdjacency i (some c)

lemma sign_energy : ∑ i, G.signSum i ^ 2 = (vN+16)*G.cleans.card := by
  let A := G.borderedAdjacency
  have pair (a : V) (ha : a ∈ G.cleans) (b : V) :
      ∑ i, A i (some a)*A i (some b) = if a = b then vN+16 else 0 := by
    obtain ⟨x,z⟩ := (mem_filter.mp ha).2
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E a)
      (fun j _ => G.E_nonneg a j)).mp z b (mem_univ b)
    have r : G.borderedDeficit (some a) (some b) = 0 := by simp [(G.entries a b).2,x,e]
    have sym (i) : A i (some a) = A (some a) i := (G.border_symm i (some a)).1
    simp_rw [sym]
    change (A*A) (some a) (some b) = _
    unfold A
    rw [G.gap6_bordered_equations.1,r]
    simp
  change ∑ i, (∑ c ∈ G.cleans, A i (some c)) ^ 2 = _
  simp only [pow_two,sum_mul_sum]
  rw [sum_comm]
  have row (a : V) (ha : a ∈ G.cleans) :
      ∑ i, ∑ b ∈ G.cleans, A i (some a)*A i (some b) = vN+16 := by
    rw [sum_comm]
    simp only [pair a ha,sum_ite_eq,ite_eq_left ha]
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul,mul_comm]

lemma thin_clean (i : V) (hi : i ∈ G.thin) (c : V) (hc : c ∈ G.cleans) :
    G.A c i = 0 ∧ ∀ j, G.E i j ≠ 0 → G.A c j = 1 := by
  obtain ⟨x,w⟩ := (mem_filter.mp hi).2
  obtain ⟨z,e⟩ := (mem_filter.mp hc).2
  have v := G.clean_neighbourhood c z e i
  rw [x,w] at v
  have r : 0 ≤ ∑ j, G.A c j*G.E i j := (G.row_bound i c).1
  have := G.an c i
  refine ⟨by omega,fun j nz => ?_⟩
  have t := sat (f := fun k => G.A c k * G.E i k) (g := G.E i)
    (fun k => mul_le_of_le_one_left (G.E_nonneg i k) (by have := G.zero_one c k; omega))
    (show G.w i ≤ _ by omega) j
  rcases G.zero_one c j with u|u
  · rw [u,zero_mul] at t; exact (nz t.symm).elim
  exact u

/-- A low vertex of deficit two misses every clean vertex, whereas
every vertex carrying any of its deficit sees the entire clean set. -/
theorem clean_thin_bound (size : m = 9) :
    (#{i | G.x p i = 0 ∧ G.w i = 0}) *
      ((#{i | G.x p i = -1 ∧ G.w i = 2})+2) ≤ 4*m+29 := by
  change G.cleans.card * (G.thin.card + 2) ≤ _
  by_cases u : G.thin = ∅
  · rw [u,card_empty]
    have h := G.clean_loss_bounds size
    unfold cleans; omega
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr u
  obtain ⟨b,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ b, G.E a b) ≠ 0 by
    change G.w a ≠ 0; rw [(mem_filter.mp ha).2.2]; decide)
  obtain ⟨c,x,z⟩ := G.clean_exists size
  have hc : c ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,x,z⟩
  have bc (j) (hj : j ∈ G.cleans) := (G.thin_clean a ha j hj).2 b nz
  have nb : b ∉ G.thin := fun h => by have := (G.thin_clean b h c hc).1; have := bc c hc; omega
  let d := (G.cleans.card : ℤ)
  have bd : G.signSum (some b) = d := by
    have t (j) (hj : j ∈ G.cleans) : G.borderedAdjacency (some b) (some j) = 1 := by
      have ne : b ≠ j := by rintro rfl; have := bc b hj; rw [G.loopless] at this; omega
      rw [(G.entries b j).1,G.symm b j,bc j hj,ite_eq_right ne]; decide
    simp [signSum,sum_congr rfl t,d]
  have td (i) (hi : i ∈ G.thin) : G.signSum (some i) = -d := by
    have t (j) (hj : j ∈ G.cleans) : G.borderedAdjacency (some i) (some j) = -1 := by
      have ne : i ≠ j := by
        rintro rfl; have := (mem_filter.mp hi).2.2; have := (mem_filter.mp hj).2.2; omega
      rw [(G.entries i j).1,G.symm i j,(G.thin_clean i hi j hj).1,ite_eq_right ne]; decide
    simp [signSum,sum_congr rfl t,d]
  have pt (j : V) (_ : j ∈ univ) :
      (if j ∈ G.thin then d^2 else 0) + (if b = j then d^2 else 0) ≤ G.signSum (some j)^2 := by
    by_cases v : b = j
    · subst j; simp [nb,bd]
    rw [ite_eq_right v,add_zero]
    split
    · rename_i h; rw [td j h,neg_sq]
    exact sq_nonneg _
  have s := sum_le_sum pt
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ b)] at s
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at s
  have t := G.sign_energy
  have n : G.signSum none = d := by
    have e (i : V) : G.borderedAdjacency none (some i) = 1 := rfl
    simp [signSum,e,d]
  rw [Fintype.sum_option,n] at t
  have dp : 0 < d := by unfold d; exact_mod_cast (card_pos.mpr ⟨c,hc⟩ : 0 < G.cleans.card)
  change _ = (vN+16)*d at t
  have res : d*(G.thin.card+2 : ℤ) ≤ 4*m+29 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [s,t]
  unfold d at res
  exact_mod_cast res

def rowEnergy (i : V) := G.w i^2 + (4*G.low i + 2*G.low i^2)*G.w i

def crossing (i : V) := if G.low i = 0 then 0 else
  ∑ j, if G.low j = 0 then G.E i j else 0

lemma crossing_nn (i : V) : 0 ≤ G.crossing i := by
  unfold crossing
  split
  · exact le_rfl
  exact sum_nonneg fun j _ => by split <;> first | exact G.E_nonneg _ _ | exact le_rfl

lemma energy_lower (size : m = 9) :
    9*vN - 18*G.T p - G.T p^2 + (vN-27)*G.Q p + 4*(∑ i, G.crossing i) ≤
      ∑ i, G.rowEnergy i := by
  let f := fun j => G.low j^2
  have swap1 := G.swap G.low G.w
  have swap2 := G.swap G.low f
  have su (i) : G.act f i = G.U p i := by simp [act,f,low,U]
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have bound : (∑ i, G.low i * G.loss i) + (∑ i, G.crossing i) ≤
      ∑ i, G.low i^2 * G.w i := by
    let e := fun i j => if G.low i = 0 then (0:ℤ) else if G.low j = 0 then G.E i j else 0
    have cut (i) : ∑ j, e i j = G.crossing i := by
      by_cases h : G.low i = 0 <;> simp [e,crossing,h]
    have b (i j : V) :
        2*(G.low i * (G.E i j*G.low j)) + e i j + e j i ≤
          G.low i^2 * G.E i j + G.low j^2 * G.E j i := by
      unfold e
      rw [G.E_symm j i]
      rcases G.range_low size i with x|x|x <;> rcases G.range_low size j with y|y|y <;>
        norm_num [x,y] <;> have := G.E_nonneg i j <;> omega
    have r := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => b i j
    simp only [sum_add_distrib] at r
    rw [sum_comm (f := fun i j => G.low j^2 * G.E j i),sum_comm (f := fun i j => e j i)] at r
    simp only [← mul_sum,cut] at r
    unfold loss mass w
    linarith only [r]
  have step (i : V) (_ : i ∈ univ) :
      G.rowEnergy i =
      (3+G.T p)*G.w i + (3*vN+18+G.T p-4*G.Q p)*G.low i +
      (vN-18-G.T p)*G.low i^2 + 4*(G.low i^2*G.w i) - 4*(G.low i*G.loss i) +
      2*(G.w i*G.act G.low i) - 2*(G.low i*G.act G.w i) +
      2*(G.low i*G.act f i) - 2*(f i*G.act G.low i) := by
    obtain ⟨hb,ha,hh,hc,hl⟩ := G.constants
    have aw : 2*G.act G.w i =
        3*vN+12+vN*G.low i-9*G.low i^2+2*G.low i^3 + G.T p-4*G.Q p+
          2*G.U p i - (7-2*G.low i)*G.w i - 4*G.loss i := by
      unfold act
      rw [G.two_Aw_identity p,hb,ha,hh,hc,hl,G.loss_eq]
      unfold low
      ring
    have row := G.row i
    rw [su i]
    change G.rowEnergy i = _ + 2*(G.w i*G.q i) - _ + _ - 2*(G.low i^2*G.q i)
    unfold rowEnergy
    rcases G.range_low size i with h|h|h <;> rw [h] at row aw ⊢
    all_goals nlinarith only [row,aw,congrArg (G.w i * ·) row]
  have r := sum_congr (s₁ := univ) rfl step
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,swap1,swap2] at r
  have W : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  rw [W] at r
  linarith only [r,bound]

def extra (i : V) :=
  G.w i - 2 + (if i ∈ G.cleans then 2 else 0) -
    (3*G.low i-G.low i^2) + (if i ∈ G.thin then 2 else 0)

lemma extra_sum : ∑ i, G.extra i =
    vN - 2*G.Q p + 3*G.T p + 2*G.cleans.card + 2*G.thin.card := by
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have wt : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  simp only [extra,sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,wt,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

lemma levels (size : m = 9) (i : V) :
    (G.low i = 0 ∧ i ∈ G.cleans ∧ G.w i = 0 ∧ G.extra i = 0) ∨
    (G.low i = 0 ∧ i ∉ G.cleans ∧ 2 ≤ G.w i ∧ G.extra i = G.w i-2) ∨
    (G.low i = 1 ∧ i ∉ G.cleans ∧ G.w i = 2 ∧ G.extra i = 0) ∨
    ((G.low i = 1 ∨ G.low i = 2) ∧ i ∉ G.cleans ∧ 4 ≤ G.w i ∧ G.extra i = G.w i-4) := by
  have odd : Odd m := by rw [size]; decide
  have ev := (G.gap6_odd_deficit_parity odd i).1
  have nn := G.w_nonneg i
  have main := G.gap6_odd_reduction (by omega)
  have d2 (x : G.x p i = -2) : 4 ≤ G.w i := by
    by_contra! h
    have ub (j) (_ : j ∈ univ) : G.E i j^2 ≤ 2*G.E i j := by
      have t : G.E i j ≤ G.w i :=
        single_le_sum (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
      nlinarith only [mul_nonneg (G.E_nonneg i j) (show 0 ≤ 2-G.E i j by omega)]
    have b := sum_le_sum ub
    rw [← mul_sum] at b
    change _ ≤ 2*G.w i at b
    have := main.2.2.2.2.2 i x
    have := G.offset_sums size
    omega
  have d1 := main.2.2.2.2.1 i
  have hc : i ∈ G.cleans ↔ G.low i = 0 ∧ G.w i = 0 := by simp [cleans,low]
  have ht : i ∈ G.thin ↔ G.low i = 1 ∧ G.w i = 2 := by
    simp only [thin,mem_filter,mem_univ,true_and,low]; omega
  have x : G.x p i = -G.low i := by simp [low]
  rw [x] at d1 d2
  simp only [extra,hc,ht]
  rcases G.range_low size i with h|h|h <;> rw [h] at d1 d2 ⊢ <;> split_ifs <;> omega

lemma energy_upper (size : m = 9) :
    let j := vN - 2*G.Q p + 3*G.T p + 2*G.cleans.card + 2*G.thin.card
    0 ≤ j ∧ (∑ i, G.rowEnergy i) ≤
      4*(vN-G.cleans.card) + 12*(vN-3*G.Q p+2*G.cleans.card) + (j+2)*j +
      6*(-3*G.T p-G.Q p) + 5*(4+j)*(G.Q p+G.T p) := by
  let j := ∑ i, G.extra i
  have nn (i) : 0 ≤ G.extra i := by have := G.levels size i; omega
  have pos : 0 ≤ j := sum_nonneg (s := univ) (fun i _ => nn i)
  have pt (i : V) (_ : i ∈ univ) : G.rowEnergy i ≤
      4 - (if i ∈ G.cleans then 4 else 0) +
      12*(G.w i - 2 + (if i ∈ G.cleans then 2 else 0)) +
      (j+2)*G.extra i + 6*(3*G.low i-G.low i^2) + 5*(4+j)*(G.low i^2-G.low i) := by
    have t : G.extra i ≤ j := single_le_sum (s := univ) (f := G.extra)
      (fun k _ => nn k) (mem_univ i)
    unfold rowEnergy
    rcases G.levels size i with ⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩
    · simp [x,c,w,e]
    · rw [ite_eq_right c,ite_eq_right c,x,e]
      rw [e] at t
      nlinarith
    · rw [ite_eq_right c,ite_eq_right c,x,w,e]; ring_nf; omega
    rw [ite_eq_right c,ite_eq_right c,e]
    rw [e] at t
    rcases x with x|x <;> rw [x] <;> nlinarith
  have r := sum_le_sum pt
  have qt : ∑ i, G.low i^2 = G.Q p := by simp [low,Q]
  have wt : ∑ i, G.w i = 3*(vN-G.Q p) := G.total_mass
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,G.low_sum,qt,wt,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  push_cast at r
  rw [← G.extra_sum]
  refine ⟨pos,r.trans (le_of_eq ?_)⟩
  unfold j; ring

lemma energy_arithmetic (n t q c u : ℤ)
    (ord : (n = 49 ∧ c ≤ 15 ∧ t ≤ 19))
    (floor : 3*q+t ≤ n+3+2*c) (ltq : t ≤ q) (prod : c*(u+2) ≤ n+16)
    (extra : 0 ≤ n-2*q-3*t+2*c+2*u)
    (energy : let j := n-2*q-3*t+2*c+2*u
              0 ≤ 7*n+20*c+t^2-(n+15)*q+(j+2)*j+5*(4+j)*(q-t)) :
    (n = 41 ∧ t ≤ 11) ∨ (n = 49 ∧ t ≤ 13) ∨ (-t)%2 ≠ 1 := by
  by_contra! h
  let j := n-2*q-3*t+2*c+2*u
  have eq : j = n-2*q-3*t+2*c+2*u := rfl
  change 0 ≤ j at extra
  change 0 ≤ 7*n+20*c+t^2-(n+15)*q+(j+2)*j+5*(4+j)*(q-t) at energy
  have ub (a : ℤ) (b : j ≤ a) : 0 ≤ 7*n+20*c+t^2-(n+15)*q+(a+2)*j+5*(4+a)*(q-t) := by
    linarith only [energy,mul_le_mul_of_nonneg_right b extra,
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr ltq)]
  obtain ⟨rfl,cc,tt⟩ := ord
  have tl : 15 ≤ t := by omega
  have low : 4 ≤ c := by omega
  have ts := mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tt)
  by_cases v : c = 4
  · have uu : u ≤ 14 := by rw [v] at prod; omega
    have b := ub 10 (by omega)
    linarith only [ts,b,v,tl,ltq,eq,uu,floor]
  have w : c+u ≤ 17 := by
    by_contra! z
    nlinarith only [prod,mul_nonneg (show 0 ≤ c-5 by omega) (sub_nonneg.mpr cc),
      mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ c+u-18 by omega),low]
  have b := ub 8 (by omega)
  linarith only [ts,b,tl,ltq,eq,w,cc]

/-- Joint restrictions on the loss, squared offsets and the numbers of
clean vertices and weight-two vertices of offset minus one. -/
theorem clean_energy_window (size : m = 9) :
    let h := -G.T p
    let d := G.Q p
    let c : ℤ := ↑(#{i | G.x p i = 0 ∧ G.w i = 0})
    let u : ℤ := ↑(#{i | G.x p i = -1 ∧ G.w i = 2})
    let j := vN-2*d-3*h+2*c+2*u
    0 ≤ j ∧ 0 ≤ 7*vN+20*c+h^2-(vN+15)*d+(j+2)*j+5*(4+j)*(d-h) := by
  have l := G.energy_lower size
  have nn := sum_nonneg (s := univ) fun i _ => G.crossing_nn i
  obtain ⟨extra,e⟩ := G.energy_upper size
  unfold cleans thin at extra e
  dsimp only
  exact ⟨by linarith only [extra],by linarith only [e,l,nn]⟩

/-- The two row moments and the clean column norm bound the total loss. -/
theorem odd_loss_bound (size : m = 9) :
    (m = 7 ∧ -G.T p ≤ 11) ∨ (m = 9 ∧ -G.T p ≤ 13) := by
  have b := G.clean_loss_bounds size
  have q := (G.offset_sums size).2.1
  have a := G.clean_thin_bound size
  obtain ⟨extra,e⟩ := G.clean_energy_window size
  have d : (G.cleans.card:ℤ)*((G.thin.card:ℤ)+2) ≤ vN+16 := by
    have h : G.cleans.card * (G.thin.card + 2) ≤ 4*m+29 := a
    have r : (G.cleans.card:ℤ)*((G.thin.card:ℤ)+2) ≤ 4*(m:ℤ)+29 := by exact_mod_cast h
    linarith only [r]
  have v := energy_arithmetic vN (-G.T p) (G.Q p) G.cleans.card G.thin.card
    (by unfold cleans; omega) (by unfold cleans; omega) q d extra e
  omega

namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

omit H in
lemma low_pair (i j : V) (x : G.low i = 1) (y : G.low j = 1) :
    G.seen j i = G.seen i j + G.q j - G.q i := by
  have a := G.commutator_eq p i j
  rw [sum_sub_distrib,show G.x p i = -1 by unfold low at x; omega,
    show G.x p j = -1 by unfold low at y; omega,sub_self,zero_mul,add_zero] at a
  simp_rw [fun k => G.E_symm k j,fun k => G.symm k j,fun k => mul_comm (G.E i k) (G.A j k)] at a
  rw [G.count_eq,G.count_eq]
  unfold seen act
  linarith only [a]

lemma low_cut (i : V) (x : G.low i = 1) :
    ∑ j, (1-G.A i j)*G.seen j i =
      (∑ j, G.E i j^2) + 3*G.red i - G.w i := by
  have sq : G.Q p = 3 := by
    have e (k) : G.x p k ^ 2 = G.low k := by
      have := H.bit k
      unfold low at *
      rcases this with z|z <;> nlinarith
    simp only [Q,e,H.total]
  have cut := (G.gap6_neighborhood_cut i).2.2
  rw [G.cut_flip,sq,H.three,show G.x p i = -1 by unfold low at x; omega] at cut
  unfold red seen act
  unfold seen act at cut
  linarith only [cut]

-- For an isolated low vertex the cut must contain the entire contribution
-- of the three low rows. Comparing that contribution with the squared
-- deficit forces the other two low vertices to be nonadjacent as well.
lemma isolated (i : V) (x : G.low i = 1) (q : G.q i = 0) : False := by
  have wi : G.w i = 2 := by have := H.wt i; omega
  have dis (k : V) : G.A i k + G.low k ≤ 1 := by
    have t := single_le_sum (s := univ) (f := fun r => G.A i r * G.low r)
      (fun r _ => mul_nonneg (G.an _ _) (H.nn r)) (mem_univ k)
    change _ ≤ G.q i at t
    rcases G.zero_one i k with u|u <;> rw [u] at t ⊢ <;> have := H.bit k <;> omega
  have pt (j : V) (_ : j ∈ univ) :
      G.low j * G.seen i j + G.low j * G.q j ≤ (1-G.A i j)*G.seen j i := by
    rcases H.bit j with y|y
    · simp only [y,zero_mul,add_zero]
      exact mul_nonneg (by have := G.zero_one i j; omega) (G.row_bound j i).1
    have a : G.A i j = 0 := by have := dis j; have := G.an i j; omega
    rw [low_pair i j x y,y,q,a]; omega
  have a := sum_le_sum pt
  rw [sum_add_distrib,H.low_cut i x] at a
  have ex : (∑ j, G.low j * G.seen i j) = ∑ j, G.E i j * G.q j :=
    G.swap G.low (G.E i)
  rw [ex] at a
  have bound (j : V) (_ : j ∈ univ) :
      G.E i j^2 + 3*(G.A i j*G.E i j) - G.E i j ≤ G.E i j*G.q j := by
    by_cases z : G.E i j = 0
    · simp [z]
    have ej : 0 < G.E i j := by have := G.E_nonneg i j; omega
    have y : G.low j = 0 := by
      rcases H.bit j with u|u
      · exact u
      have := H.part j i u
      rw [G.E_symm j i] at this
      have := H.internal i x
      omega
    have wj := H.wt j
    have di : G.E i j ≤ 2 := by
      rw [← wi]
      exact single_le_sum (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
    have dj := G.endpoint i j
    have := (G.row_bound j i).1
    have := (G.row_bound i j).1
    rcases G.zero_one i j with u|u
    · rw [u]
      have h : 1 ≤ G.q j := by omega
      nlinarith only [h,di,ej]
    have b := G.cross i j x y
    have h := H.count j
    have step : G.E i j = 1 ∧ G.q j = 3 := by omega
    rw [u,step.1,step.2]; decide
  have b := sum_le_sum bound
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at b
  change _ + 3*G.red i - G.w i ≤ _ at b
  obtain ⟨j,k,hj,hk,aj⟩ := G.three_low_edge H.size H.three
  have yj : G.low j = 1 := by simp [low,hj]
  have yk : G.low k = 1 := by simp [low,hk]
  have v := single_le_sum (s := univ) (f := fun r => G.A j r * G.low r)
    (fun r _ => mul_nonneg (G.an _ _) (H.nn r)) (mem_univ k)
  change _ ≤ G.q j at v
  rw [aj,yk] at v
  have u := single_le_sum (s := univ) (f := fun r => G.low r * G.q r)
    (fun r _ => mul_nonneg (H.nn r) (H.count r).1) (mem_univ j)
  rw [yj] at u
  omega

end Triple

/-- At loss three the lower degree class induces a path or a triangle. -/
theorem three_no_isolated (size : m = 9) (t : G.T p = -3) (i : V)
    (x : G.x p i = -1) :
    (G.S p i = -1 ∧ G.w i = 4) ∨ (G.S p i = -2 ∧ G.w i = 6) := by
  have H : Triple G := ⟨by omega,t,G.clean_exists size⟩
  have y : G.low i = 1 := by simp [low,x]
  have := H.wt i
  have a := H.misses i i y
  rw [G.loopless] at a
  have := H.count i
  have ne : G.q i ≠ 0 := H.isolated i y
  have := G.count_eq i
  omega

/-- The directed red deficit differs from the red degree sum times
the page limit by six times the red triangle count. -/
theorem red_residue (odd : Odd m) :
    (∑ i, ∑ j, G.A i j * G.E i j) % 6 = ((m-1 : ℤ)*(vN*p + G.T p)) % 6 := by
  let f := fun i j k : V => if i < j ∧ i < k then G.A i j * (G.A i k * G.A k j) else 0
  have rot (g : V → V → V → ℤ) :
      (∑ i, ∑ j, ∑ k, g j k i) = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have part (i j k : V) :
      G.A i j * (G.A i k * G.A k j) = f i j k + f j k i + f k i j := by
    unfold f
    by_cases a : i = j
    · subst j; simp [G.loopless]
    by_cases b : j = k
    · subst k; simp [G.loopless]
    by_cases c : i = k
    · subst k; simp [G.loopless]
    rw [G.symm j k,G.symm j i,G.symm k i]
    split_ifs <;> first | ring1 | omega
  have tri : (∑ i, ∑ j, G.A i j * G.A2 i j) = 3*(∑ i, ∑ j, ∑ k, f i j k) := by
    conv_lhs => simp only [A2,mul_sum,part,sum_add_distrib]
    rw [rot f,rot (fun i j k => f j k i),rot f]; ring
  have edge (i j) : G.A i j * G.E i j = (m-1 : ℤ)*G.A i j - G.A i j*G.A2 i j := by
    by_cases a : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with u|u <;> simp [E,u,a]
  have degs : (∑ i, ∑ j, G.A i j) = vN*p + G.T p := by
    simp only [T,x,deg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  have eq : (∑ i, G.red i) = (m-1 : ℤ)*(vN*p + G.T p) - 3*(∑ i, ∑ j, ∑ k, f i j k) := by
    unfold red seen act
    simp only [edge,sum_sub_distrib,← mul_sum,tri,degs]
  have a : (∑ i, G.red i) = 2*(∑ i, G.red i / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by have := G.color odd i; omega
  have b : (m-1 : ℤ)*(vN*p + G.T p) = 2*(((m-1 : ℤ)/2)*(vN*p + G.T p)) := by
    obtain ⟨r,h⟩ := odd
    rw [← mul_assoc,show 2*((m-1 : ℤ)/2) = (m-1 : ℤ) by omega]
  change (∑ i, G.red i) % 6 = _
  omega

/-- Necessary alternatives for a graph at order 49. -/
theorem forty_nine_remaining (F : BookGraph 49 9 15) :
    let h := -F.T 23
    (h = 3 ∨ h = 5 ∨ h = 7 ∨ h = 9 ∨ h = 11 ∨ h = 13) ∧
    (h = 5 → ∀ i, F.x 23 i = -1 ∨ F.x 23 i = 0) ∧
    (h = 3 → ∀ i, F.x 23 i = -1 →
      (F.S 23 i = -1 ∧ F.w i = 4) ∨ (F.S 23 i = -2 ∧ F.w i = 6)) := by
  have a := clean_loss_bounds (m := 9) F rfl
  have lo : 3 ≤ -F.T 23 ∧ (-F.T 23)%2 = 1 := ⟨a.1,a.2.1⟩
  have hi : -F.T 23 ≤ 13 := ((odd_loss_bound (m := 9) F rfl).resolve_left
    (by omega)).2
  dsimp only
  exact ⟨by omega, fun e => five_two_degrees (m := 9) F rfl
    (show F.T 23 = -5 by omega), fun e => three_no_isolated (m := 9) F rfl
    (show F.T 23 = -3 by omega)⟩

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
