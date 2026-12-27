module
public import LeapsInBounds.Proofs.BookRamsey915.Cycles
public import LeapsInBounds.Proofs.BookRamsey915.Offsets

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph
set_option maxHeartbeats 1200000

variable {m : ℕ}
variable (G : BookGraph (4*m + 13) m (m + 6))
local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "vN" => (4*(m : ℤ) + 13)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 3*(vN - G.Q p) := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 3 + G.T p - 3*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  ring

private lemma aw (i : V) : 2 * (∑ j, G.A i j * G.w j) =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 +
    G.T p - 4 * G.Q p + 2 * G.U p i - (7 + 2 * G.x p i) * G.w i + 4 * G.R p i := by
  obtain ⟨hb, ha, hh, hc, hl⟩ := G.params
  rw [G.two_Aw_identity p, hb, ha, hh, hc, hl]
  ring
-- Bordering the signed adjacency matrix removes the constant term in its square.
theorem gap6_bordered_equations :
    (∀ i j, (G.borderedAdjacency * G.borderedAdjacency) i j =
      (if i = j then vN+16 else 0) - 4*G.borderedDeficit i j) ∧
    G.borderedAdjacency * G.borderedDeficit = G.borderedDeficit * G.borderedAdjacency := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  have b (i j) : A i j = G.B i j := by cases i <;> cases j <;> rfl
  have d (i j) : D i j = G.K i j := by cases i <;> cases j <;> rfl
  have sq (i j) : (A*A) i j = (if i = j then vN+16 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,b,d,G.squareB]
  refine ⟨sq,?_⟩
  change A * D = D * A
  ext i j
  have e := congrArg (fun M => M i j) (Matrix.mul_assoc A A A)
  change (A*A*A) i j = (A*(A*A)) i j at e
  rw [Matrix.mul_apply (M := A*A),Matrix.mul_apply (N := A*A)] at e
  simp only [sq,sub_mul,mul_sub,ite_mul,
    mul_ite,zero_mul,mul_zero,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,
    mul_assoc,mul_left_comm _ (4 : ℤ),← mul_sum] at e
  simp only [Matrix.mul_apply]
  linarith only [e]

/-- Every closed family of normal vertices of deficit two has bounded size. -/
theorem gap6_cycle_bound (size : m = 7 ∨ m = 9 ∨ m = 11)
    (C : Finset V) (normal : ∀ i ∈ C, G.x p i = 0 ∧ G.w i = 2)
    (closed : ∀ i ∈ C, ∀ j ∉ C, G.E i j = 0) :
    let t := 4*vN - 2 + 2*G.T p
    let r := vN+1-(C.card : ℤ)
    t ≤ C.card ∨ (t-C.card)^2 ≤ r^2*(r+15) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let F := C.image some
  have b (i j) : A i j = G.B i j := by cases i <;> cases j <;> rfl
  have d (i j) : D i j = G.K i j := by cases i <;> cases j <;> rfl
  have sval : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15 := by omega
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have range (i : V) : -2 ≤ G.x p i ∧ G.x p i ≤ 0 :=
    ⟨G.degree_floor_nonsquare sval i,((G.gap6_odd_reduction ord).1 i).2⟩
  have herm : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply,b,G.symB j i]
  have entry (i j) : if i = j then -2 ≤ A i j ∧ A i j ≤ 4 else A i j = -1 ∨ A i j = 1 := by
    rw [b]
    cases i <;> cases j <;> simp [B]
    rename_i i j
    by_cases e : i = j
    · subst j; simp [G.loopless]; have := range i; omega
    simp only [ite_eq_right e]; have := G.zero_one i j; omega
  have mem (i) (hi : i ∈ F) : ∃ a ∈ C, some a = i := mem_image.mp hi
  have core (i : V) (hi : i ∈ C) (j : V) : D (some i) (some j) = G.E i j := by
    simp [d,K,(normal i hi).1]
  have dc (i) (hi : i ∈ F) : 0 ≤ A i i := by
    obtain ⟨a,ha,rfl⟩ := mem i hi
    simp [b,B,G.loopless,(normal a ha).1]
  have ks (i j : F) : D i j = D j i := by rw [d,d,G.symK]
  have nn (i j : F) : 0 ≤ D i j := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    obtain ⟨c,_,ec⟩ := mem _ j.property
    rw [← ea,← ec,core a ha]; exact G.E_nonneg _ _
  have diag (i : F) : D i i = 0 := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea,core a ha,G.ed]
  have zero (i : F) (j) (hj : j ∉ F) : D i j = 0 := by
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea]
    cases j with
    | none => simp [d,K,(normal a ha).1]
    | some j => rw [core a ha,closed a ha j (fun h => hj (mem_image_of_mem _ h))]
  have restrict (f : Option V → ℤ) (hf : ∀ j ∉ F, f j = 0) :
      ∑ a : F, f a = ∑ j, f j := by
    rw [← sum_subtype F (fun _ => Iff.rfl) f]
    exact sum_subset (subset_univ _) fun j _ => hf j
  have row (i : F) : ∑ j : F, D i j = 2 := by
    rw [restrict (D i) (zero i)]
    obtain ⟨a,ha,ea⟩ := mem _ i.property
    rw [← ea,Fintype.sum_option]
    simp only [core a ha]
    rw [d,K,(normal a ha).1,neg_zero,zero_add]
    exact (normal a ha).2
  have sq (i : F) (j) : (A*A) i j = (if i.val = j then (↑(4*m+29) : ℤ) else 0) -
      4*(∑ a : F, if a.val = j then D i a else 0) := by
    rw [restrict (fun a => if a = j then D i a else 0) (by
      intro a na; simp [zero i a na]),sum_ite_eq',ite_eq_left (mem_univ _)]
    have t := G.gap6_bordered_equations.1 i j
    change (A*A) i j = (if i.val = j then vN+16 else 0) - 4*D i j at t
    rw [t]; push_cast; ring_nf
  have card : F.card = C.card := card_image_of_injective C (Option.some_injective _)
  have ub : C.card ≤ 4*m+13 := by simpa using card_le_univ C
  have tr : A.trace = 4*vN - 2 + 2*G.T p := by
    simp only [Matrix.trace,Matrix.diag_apply,b,Fintype.sum_option,B,G.loopless,ite_true,
      sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T]
    push_cast; ring
  have t := OddCycles.cycle_trace A herm entry F (fun i j => D i j) dc ks nn row diag
    (by omega) (4*m+29) (by omega) sq
  have c : (Fᶜ.card : ℤ) = vN+1-C.card := by
    rw [card_compl,Fintype.card_option,Fintype.card_fin,card]; omega
  rw [tr,c,card] at t
  exact t

private def weight (i : V) := -G.x p i
private def countLow (i : V) := ∑ j, G.A i j * G.weight j
private def loss (i : V) := ∑ j, G.E i j * G.weight j
private def neighbours (f : V → ℤ) (i : V) := ∑ j, G.A i j * f j

structure SplitRows (G : BookGraph (4*m+13) m (m+6)) : Prop where
  two : ∀ i, G.x p i = -1 ∨ G.x p i = 0

namespace SplitRows
variable {G : BookGraph (4*m+13) m (m+6)} (C : SplitRows G)
include C

private lemma binary (i : V) : G.weight i = 1 ∨ G.weight i = 0 := by
  unfold weight; have := C.two i; omega

private lemma rows (i : V) :
    G.deg i = p-G.weight i ∧
    G.w i = 3+G.T p+2*G.weight i+2*G.countLow i ∧
    2*G.neighbours G.w i = 3*vN+12+(vN-7)*G.weight i+5*G.T p+2*G.countLow i -
      (7-2*G.weight i)*G.w i - 4*G.loss i := by
  have sq (j : V) : G.x p j^2 = -G.x p j := by rcases C.two j with h|h <;> rw [h] <;> decide
  have us : G.U p i = -G.S p i := by simp only [U,S,sq,mul_neg,sum_neg_distrib]
  have qt : G.Q p = -G.T p := by simp only [Q,sq,sum_neg_distrib,T]
  have a : G.countLow i = -G.S p i := by simp [S,countLow,weight]
  have b : G.loss i = -G.R p i := by simp [R,loss,weight]
  rw [a,b]
  unfold weight neighbours
  have r := G.rowW i
  have w := G.aw i
  rcases C.two i with h|h <;> rw [h] at r w ⊢ <;>
    refine ⟨?_,?_,?_⟩
  all_goals first | (rw [G.dx,h]; ring) | linarith only [w,r,qt,us]

private lemma lossBounds (i : V) : 0 ≤ G.loss i ∧ G.loss i ≤ G.w i := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (G.E_nonneg i j) (by have := C.binary j; omega)
  exact sum_le_sum fun j _ => mul_le_of_le_one_right (G.E_nonneg i j) (by have := C.binary j; omega)

private lemma total : G.W = 3*(vN+G.T p) := by
  have sq (j : V) : G.x p j^2 = -G.x p j := by rcases C.two j with h|h <;> rw [h] <;> decide
  rw [G.totalW,show G.Q p = -G.T p by simp only [Q,sq,sum_neg_distrib,T]]
  ring

omit C in
private lemma wt : ∑ j, G.weight j = -G.T p := by simp [weight,T]

omit C in
private lemma symmetric (f : V → ℤ) :
    (∑ i, G.weight i * G.neighbours f i) = ∑ i, f i * G.countLow i := by
  simp only [neighbours,countLow,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring
end SplitRows

private lemma loss_zero (i) (z : G.R p i = 0)
    (two : ∀ j, G.x p j = -1 ∨ G.x p j = 0) (j) (x : G.x p j = -1) :
    G.E i j = 0 := by
  have t : ∑ k, G.E i k * (-G.x p k) = 0 := by simp only [mul_neg,sum_neg_distrib]; exact neg_eq_zero.mpr z
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun k => G.E i k * (-G.x p k))
    (fun k _ => mul_nonneg (G.E_nonneg i k) (by have := two k; omega))).mp t j (mem_univ j)
  simpa [x] using e

/-- At loss three an isolated low vertex cannot coexist with an edge between
other low vertices when all normal rows are positive. -/
theorem three_isolated_forces_independent (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (i : V) (x : G.x p i = -1) (w : G.w i = 2) :
    ∀ j, G.x p j = -1 → G.w j = 2 := by
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  have lo (j) : 2 ≤ G.w j := by
    rcases C.two j with u|u
    · exact (G.gap6_odd_reduction ord).2.2.2.2.1 j u
    have := (G.gap6_odd_deficit_parity (by rcases size with h|h|h <;> rw [h] <;> decide) j).1
    have := floor j u
    have := G.w_nonneg j
    omega
  have wt : G.weight i = 1 := by simp [weight,x]
  obtain ⟨d,r,a⟩ := C.rows i
  rw [wt] at d r a
  have c : G.countLow i = 0 := by omega
  have pt (j) (_ : j ∈ univ) : 2-2*G.A i j ≤ G.w j-G.A i j*G.w j := by
    rcases G.zero_one i j with u|u <;> rw [u] <;> linarith [lo j]
  have rev : (∑ j, (G.w j-G.A i j*G.w j)) ≤ ∑ j, (2-2*G.A i j) := by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    change G.W-G.neighbours G.w i ≤ ↑(4*m+13)*2 - 2*G.deg i
    push_cast
    linarith only [C.total,a,three,d,w,c,(C.lossBounds i).2]
  intro j xj
  have e := single_le_sum (s := univ) (f := fun k => G.A i k*G.weight k)
    (fun k _ => mul_nonneg (G.a0 i k) (by have := C.binary k; omega)) (mem_univ j)
  change _ ≤ G.countLow i at e
  have z : G.A i j = 0 := by simp [weight,xj,c] at e; exact le_antisymm e (G.a0 i j)
  have f := single_le_sum (s := univ) (f := fun k => G.w k-G.A i k*G.w k-(2-2*G.A i k))
    (fun k hk => sub_nonneg.mpr (pt k hk)) (mem_univ j)
  rw [sum_sub_distrib,z] at f
  linarith only [rev,f,lo j]

/-- Every low vertex has a low neighbour if all normal rows are positive. -/
theorem three_low_nonisolated (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (i : V) (x : G.x p i = -1) : 4 ≤ G.w i := by
  have ord : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  by_contra! h
  have lo := (G.gap6_odd_reduction ord).2.2.2.2.1 i x
  have := (G.gap6_odd_deficit_parity (by rcases size with a|a|a <;> rw [a] <;> decide) i).1
  have two := G.three_isolated_forces_independent size three floor i x (by omega)
  obtain ⟨rows,loss,sep⟩ := G.three_low_partition ord three floor two
  let D := univ.filter fun j => G.x p j = 0 ∧ G.w j = 2
  have mem (j) : j ∈ D ↔ G.x p j = 0 ∧ G.w j = 2 := by simp [D]
  have closed (j) (hj : j ∈ D) (k) (hk : k ∉ D) : G.E j k = 0 := by
    obtain ⟨xj,wj⟩ := (mem j).mp hj
    rcases C.two k with u|u
    · exact G.loss_zero j (by rw [loss,xj,mul_zero]) C.two k u
    rw [G.E_symm]
    exact sep k ((rows k).resolve_left (fun w => hk ((mem k).mpr ⟨u,w⟩))) j wj
  have pt (j) (_ : j ∈ univ) : (if j ∈ D then (4 : ℤ) else 0) =
      6-G.w j+4*G.x p j := by
    simp only [mem]
    have := C.two j
    have := rows j
    have := two j
    split <;> omega
  have sum := sum_congr (s₁ := univ) rfl pt
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,← mul_sum] at sum
  change _ = _ - G.W + 4*G.T p at sum
  have card : (D.card : ℤ) = 3*m+9 := by rw [C.total,three] at sum; omega
  have b := G.gap6_cycle_bound size D (fun j hj => (mem j).mp hj) closed
  dsimp only at b
  rw [card,three] at b
  rcases size with rfl|rfl|rfl <;> norm_num at b

theorem forty_nine_seven_exclusion (hm : m = 9) (seven : G.T p = -7)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) : False := by
  have C : SplitRows G := ⟨(G.two_degrees_of_positive_rows (by omega) floor).1⟩
  have rows := (G.seven_low_rows (.inl hm) seven floor).2 hm
  let D := univ.filter fun j => G.x p j = 0
  have mem (j) : j ∈ D ↔ G.x p j = 0 := by simp [D]
  have closed (i) (hi : i ∈ D) (j) (hj : j ∉ D) : G.E i j = 0 :=
    G.loss_zero i (by rw [(rows i).2,(mem i).mp hi,mul_zero]) C.two j
      ((C.two j).resolve_right (mt (mem j).mpr hj))
  have card : D.card = 42 := by
    have a (i) (_ : i ∈ univ) : (if i ∈ D then (1 : ℤ) else 0) = 1+G.x p i := by
      simp only [mem]; rcases C.two i with e|e <;> norm_num [e]
    have t := sum_congr (s₁ := univ) rfl a
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    unfold T at seven
    omega
  have b := G.gap6_cycle_bound (by omega) D (fun i hi =>
    ⟨(mem i).mp hi,by rw [(rows i).1,(mem i).mp hi]; norm_num⟩) closed
  dsimp only at b
  rw [card,seven,show (m : ℤ) = 9 by omega] at b
  norm_num at b

private def deficitAction (f : V → ℤ) (i : V) := ∑ j, G.E i j * f j

private lemma secondAction (f : V → ℤ) (a : ℤ)
    (support : ∀ j, f j ≠ 0 → G.weight j = a) (i : V) :
    G.neighbours (G.neighbours f) i =
      (m+4-G.weight i-a)*(∑ j, f j) - (5-G.weight i-a)*G.neighbours f i +
        (m+1+G.weight i)*f i - G.deficitAction f i := by
  have t (j) : G.A2 i j*f j =
      (m+4-G.weight i-a)*f j - (5-G.weight i-a)*(G.A i j*f j) +
      (if i = j then (m+1+G.weight i)*f j else 0) - G.E i j*f j := by
    by_cases h : f j = 0
    · simp [h]
    rw [← support j h,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1]
    unfold weight
    split_ifs <;> ring
  have e : G.neighbours (G.neighbours f) i = ∑ j, G.A2 i j * f j := by
    simp only [neighbours,A2,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [e]
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,
    neighbours,deficitAction]

private lemma equal_terms {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma exchange (f g : V → ℤ) :
    (∑ i, f i * G.neighbours g i) = ∑ i, g i * G.neighbours f i := by
  simp only [neighbours,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.symm j i]; ring

-- The excess above the minimal row weight is twice f. Exactly four
-- vertices have excess two. The other three low vertices see all four.
private lemma missed (three : G.T p = -3) (i : V) :
    ∑ j, (1-G.A i j)*G.weight j = 3-G.countLow i := by
  simp [sub_mul,sum_sub_distrib,countLow,SplitRows.wt,three]

private lemma count_bound (C : SplitRows G) (three : G.T p = -3) (i : V) :
    G.countLow i + G.weight i ≤ 3 := by
  have t := single_le_sum (s := univ) (f := fun j => (1-G.A i j)*G.weight j)
    (fun j _ => mul_nonneg (by have := G.zero_one i j; omega) (by have := C.binary j; omega))
    (mem_univ i)
  rw [G.missed three,G.loopless] at t
  omega

private theorem evenDouble {N : ℕ} (M : Fin N → Fin N → ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0) :
    Even (∑ i, ∑ j, M i j) := by
  let f := fun i j => if i < j then M i j else 0
  have he (i j) : M i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j; simp [f, hd]
    · simp [f, h, h.not_gt, hs j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]


/-- A clean vertex fixes how much of any deficit row lies in its neighbourhood. -/
theorem clean_neighbourhood (c : V) (x : G.x p c = 0) (z : G.w c = 0) (i : V) :
    2*(∑ j, G.A c j * G.E i j) =
      G.w i - 3*G.x p i - G.x p i^2 + 2*G.x p i*(4+G.x p i)*G.A c i := by
  have zero (k) : G.E c k = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := G.E c) (fun u _ => G.E_nonneg c u)).mp z k (mem_univ k)
  by_cases e : c = i
  · subst i; simp [zero,z,x]
  have ex := G.commutator_eq p c i
  rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,ite_eq_right e] at ex
  simp only [zero,zero_mul,sub_zero,x,fun k => G.E_symm k i] at ex
  have a := G.rowW c
  rw [x,z] at a
  linarith only [a,G.rowW i,ex]

/-- At loss three, the deficit from a low vertex to the other low vertices
is at most its number of low neighbours whenever a clean vertex exists. -/
theorem three_clean_internal (size : m = 7 ∨ m = 9 ∨ m = 11) (three : G.T p = -3)
    (c : V) (x : G.x p c = 0) (z : G.w c = 0) :
    (∀ i, G.x p i = -1 → G.A c i = 0 ∧ G.S p i ≤ G.R p i) ∧
    (∑ i, G.x p i * G.R p i) ≤ ∑ i, G.x p i * G.S p i := by
  let C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  have pa (j) : G.A c j + G.weight j ≤ 1 := by
    have t : G.A c j * G.weight j ≤ G.countLow c :=
      single_le_sum (s := univ) (f := fun k => G.A c k * G.weight k)
        (fun k _ => mul_nonneg (G.a0 _ _) (by have := C.binary k; omega)) (mem_univ j)
    have a := (C.rows c).2.1
    have b : G.weight c = 0 := by simp [weight,x]
    rcases G.zero_one c j with u|u <;> rw [u] at t ⊢ <;> have := C.binary j <;> omega
  have low (i) (xi : G.x p i = -1) : G.A c i = 0 ∧ G.S p i ≤ G.R p i := by
    have nonedge : G.A c i = 0 := by
      have h := pa i; unfold weight at h; have := G.a0 c i; omega
    have eq := G.clean_neighbourhood c x z i
    have r := G.rowW i
    rw [xi,nonedge] at eq
    rw [three,xi] at r
    have ub (j) (_ : j ∈ univ) : G.A c j * G.E i j - G.E i j * G.x p j ≤ G.E i j := by
      have h := pa j
      unfold weight at h
      linarith only [mul_le_mul_of_nonneg_right h (G.E_nonneg i j)]
    have u := sum_le_sum ub
    rw [sum_sub_distrib] at u
    change _ - G.R p i ≤ G.w i at u
    exact ⟨nonedge,by linarith only [eq,r,u]⟩
  refine ⟨low,sum_le_sum fun i _ => ?_⟩
  rcases C.two i with u|u
  · rw [u]; linarith only [(low i u).2]
  simp [u]

section Independent
namespace SplitRows
variable {G : BookGraph (4*m+13) m (m+6)}

private lemma cross (i j : V) (x : G.weight i = 1) (y : G.weight j = 0) :
    (∑ k, G.A i k * G.E k j) = (∑ k, G.E i k * G.A k j) +
      G.countLow j - G.countLow i + 3*G.A i j + G.E i j - 2 := by
  have ne : i ≠ j := by rintro rfl; omega
  have a := G.commutator_eq p i j
  have h : G.x p i = -1 := by unfold weight at x; omega
  have u : G.x p j = 0 := by unfold weight at y; omega
  rw [sum_sub_distrib,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
    h,u,ite_eq_right ne] at a
  have e (k) : G.countLow k = -G.S p k := by simp [countLow,weight,S]
  rw [e,e]
  linarith only [a]

end SplitRows

private lemma three_stats (C : SplitRows G) (three : G.T p = -3) :
    (∑ i, G.countLow i) = 6*m+12 ∧ (∑ i, G.countLow i^2) =
      12*m+24 - 3*(∑ i, G.weight i * G.countLow i) - ∑ i, G.weight i * G.loss i := by
  have wt : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,three]; decide
  have t (i) : G.weight i * G.neighbours (fun _ => 1) i = (p-1)*G.weight i := by
    have d : G.neighbours (fun _ => 1) i = G.deg i := by simp [neighbours,deg]
    rw [d,(C.rows i).1]
    rcases C.binary i with u|u <;> rw [u] <;> ring
  have a := G.exchange G.weight (fun _ => 1)
  simp only [t,← mul_sum,wt,one_mul] at a
  change _ = ∑ i, G.countLow i at a
  refine ⟨by linarith only [a],?_⟩
  have e (i) : G.weight i * G.neighbours G.countLow i =
      (3*(m+2:ℤ)+m+2)*G.weight i - 3*(G.weight i*G.countLow i) - G.weight i*G.loss i := by
    rcases C.binary i with x|x
    · have h := G.secondAction G.weight 1 (fun j nz => (C.binary j).resolve_right nz) i
      change G.neighbours G.countLow i = _ - _ * G.countLow i + _ - G.loss i at h
      rw [wt,x] at h
      rw [h,x]; ring
    simp [x]
  have z := G.exchange G.weight G.countLow
  simp only [e,sum_sub_distrib,← mul_sum,wt] at z
  change _ = ∑ i, G.countLow i*G.countLow i at z
  simp only [pow_two]
  linarith only [z]

/-- Two moments of the number of low neighbours fix the distribution
of the positive normal rows once the low subgraph and its deficit are given. -/
private lemma independent_support (C : SplitRows G) (three : G.T p = -3)
    (low : ∀ i, G.x p i = -1 → G.w i = 2) (c) (z : G.x p c = 0) (e : G.w c = 0) :
    ∀ j, G.loss j ≠ 0 → G.A j c = 1 ∧ G.weight j = 0 := by
  have act : ∑ j, G.loss j = 6 := by
    unfold loss
    rw [sum_comm]
    have a (i) : ∑ j, G.E j i*G.weight i = 2*G.weight i := by
      simp_rw [fun j => G.E_symm j i,← sum_mul]
      change G.w i * G.weight i = _
      rcases C.binary i with x|x
      · rw [low i (by unfold weight at x; omega)]
      simp [x]
    rw [show (∑ i, ∑ j, G.E j i*G.weight i) = ∑ i, 2*G.weight i from
        sum_congr rfl fun i _ => a i,← mul_sum,SplitRows.wt,three]; decide
  have u := G.clean_incidence C.two c z e
  have t (i) : -G.x p i * G.w i = 2*G.weight i := by
    rcases C.two i with a|a
    · rw [low i a,weight,mul_comm]
    simp [a,weight]
  have d (i) : G.R p i = -G.loss i := by simp [R,loss,weight]
  simp only [t,d,mul_neg,sum_neg_distrib,← mul_sum,SplitRows.wt,three] at u
  have eq (j) := equal_terms (s := univ) (f := fun k => G.A c k * G.loss k) (g := G.loss)
    (fun k _ => mul_le_of_le_one_left (C.lossBounds k).1 (by have := G.zero_one c k; omega))
    (by linarith only [act,u]) (mem_univ j)
  intro j hj
  have a : G.A c j = 1 := by
    rcases G.zero_one c j with h|h
    · have a1 := eq j
      rw [h,zero_mul] at a1; omega
    exact h
  have b : G.A c j*G.weight j ≤ G.countLow c :=
    single_le_sum (s := univ) (f := fun k => G.A c k * G.weight k)
      (fun k _ => mul_nonneg (G.a0 _ _) (by have := C.binary k; omega)) (mem_univ j)
  rw [a,one_mul] at b
  have := (C.rows c).2.1
  have := C.binary j
  unfold weight at *
  rw [G.symm]; omega

/-- If the three low vertices are independent, at least three normal
vertices have zero deficit. -/
theorem three_independent_clean (size : m = 7 ∨ m = 9 ∨ m = 11)
    (three : G.T p = -3) (low : ∀ i, G.x p i = -1 → G.w i = 2) :
    3 ≤ (univ.filter fun i => G.x p i = 0 ∧ G.w i = 0).card := by
  have C : SplitRows G := ⟨G.three_two_degrees (by omega) three⟩
  let D := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0
  have clean : ∃ c ∈ D, True := by
    by_contra! h
    have floor (i) (x : G.x p i = 0) : G.w i ≠ 0 :=
      fun w => h i (by simp [D,x,w])
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.x p i ≠ 0 by
      change G.T p ≠ 0; omega)
    have a := (C.two i).resolve_right nz
    have := G.three_low_nonisolated size three floor i a
    have := low i a; omega
  obtain ⟨c,hc,_⟩ := clean
  obtain ⟨cz,cw⟩ := (mem_filter.mp hc).2
  have sup := G.independent_support C three low c cz cw
  have l0 (i) (x : G.weight i = 1) : G.loss i = 0 := by
    by_contra z
    have := sup i z; omega
  have lsum : ∑ i, G.weight i*G.loss i = 0 := sum_eq_zero fun i _ => by
    rcases C.binary i with x|x
    · rw [l0 i x,mul_zero]
    rw [x,zero_mul]
  have lowRow (i) (x : G.weight i = 1) : G.w i = 2 ∧ G.countLow i = 0 := by
    have a := low i (by unfold weight at x; omega)
    have := (C.rows i).2.1; omega
  have cases (i) : (i ∈ D ∧ G.countLow i = 0 ∧ G.w i = 0) ∨
      (i ∉ D ∧ G.countLow i = 0 ∧ G.w i = 2) ∨
      (i ∉ D ∧ G.countLow i = 1 ∧ G.w i = 2) ∨
      (i ∉ D ∧ G.countLow i = 2 ∧ G.w i = 4) ∨
      (i ∉ D ∧ G.countLow i = 3 ∧ G.w i = 6) := by
    simp only [D,mem_filter,mem_univ,true_and]
    have := G.count_bound C three i
    have := (C.rows i).2.1
    have := G.w_nonneg i
    have := C.binary i
    have := lowRow i
    unfold weight at *; omega
  have pt (i) (_ : i ∈ univ) :
      G.countLow i^2-4*G.countLow i+3 ≤
        (if i ∈ D then (3:ℤ) else 0)+3*G.weight i := by
    have := (C.rows i).2.1
    rcases cases i with ⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩ <;>
      simp only [u,h,ite_true,ite_false] <;> omega
  obtain ⟨s1,s2⟩ := G.three_stats C three
  have st : ∑ i, G.weight i*G.countLow i = 0 := sum_eq_zero fun i _ => by
    rcases C.binary i with u|u
    · rw [(lowRow i u).2,mul_zero]
    rw [u,zero_mul]
  rw [st,mul_zero,sub_zero] at s2
  have a := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s1,s2,lsum,SplitRows.wt,three] at a
  change 3 ≤ D.card
  by_contra! less
  have card : D.card = 2 := by omega
  have flat (i) : G.countLow i ≠ 2 := by
    have e := equal_terms pt (by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,s1,s2,lsum,
        SplitRows.wt,three]; omega) (mem_univ i)
    intro t; rw [t] at e; have := C.binary i; split at e <;> omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.loss i ≠ 0 by
    have t := G.clean_incidence C.two c cz cw
    intro z
    have zero (i) := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.loss)
      (fun j _ => (C.lossBounds j).1)).mp z i (mem_univ i)
    have r (i) : G.R p i = 0 := by simpa [R,loss,weight] using zero i
    have nn : 0 ≤ ∑ j, -G.x p j * G.w j :=
      sum_nonneg fun j _ => mul_nonneg (by have := C.two j; omega) (G.w_nonneg _)
    simp only [r,mul_zero,sum_const_zero] at t; omega)
  have x := (sup i nz).2
  have all (j) (hj : j ∈ D) : G.A i j = 1 := by
    obtain ⟨u,v⟩ := (mem_filter.mp hj).2
    exact (G.independent_support C three low j u v i nz).1
  let H := univ.filter fun j => G.w j = 6
  have row (j) : G.A i j*G.w j = 2*G.A i j - (if j ∈ D then 2 else 0) +
      (if j ∈ H then 4*G.A i j else 0) := by
    simp only [H,mem_filter,mem_univ,true_and]
    rcases cases j with ⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩|⟨h,u,t⟩
    · norm_num [h,t,all j h]
    · norm_num [h,t]; ring
    · norm_num [h,t]; ring
    · exact (flat j u).elim
    norm_num [h,t]; ring
  have act : G.neighbours G.w i = 2*G.deg i - 4 + 4*(∑ j ∈ H, G.A i j) := by
    simp only [neighbours,row,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card,deg]
    norm_num
  have li := C.lossBounds i
  obtain ⟨d,r,u⟩ := C.rows i
  rw [x] at d r u
  have pos : 0 < G.countLow i := by omega
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, G.E i j*G.weight j ≠ 0 from nz)
  have y : G.weight j = 1 := by
    rcases C.binary j with b|b
    · exact b
    rw [b,mul_zero] at hj; contradiction
  have ee : 1 ≤ G.E i j := by rw [y,mul_one] at hj; have := G.E_nonneg i j; omega
  have bound : G.loss i ≤ 1 := by
    have b : ∑ k, G.A j k * G.E k i ≤ G.w i - G.loss i := by
      unfold w loss
      rw [← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [G.E_symm k i]
      rcases C.binary k with z|z
      · have a : G.A j k * G.weight k ≤ G.countLow j :=
          single_le_sum (s := univ) (f := fun t => G.A j t * G.weight t)
            (fun t _ => mul_nonneg (G.a0 _ _) (by have := C.binary t; omega)) (mem_univ k)
        rw [z,mul_one,(lowRow j y).2] at a
        rw [show G.A j k = 0 by have := G.a0 j k; omega,z]; ring_nf; exact le_rfl
      rcases G.zero_one j k with v|v <;> rw [v,z] <;> linarith [G.E_nonneg i k]
    have e := SplitRows.cross (G := G) j i y x
    rw [G.symm j i,G.E_symm j i,(lowRow j y).2] at e
    have nn : 0 ≤ ∑ k, G.E j k * G.A k i := sum_nonneg fun k _ =>
      mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)
    have t : G.countLow i ≤ 2+G.A i j := by
      have a : (1-G.A i j)*G.weight j ≤ 3-G.countLow i := by
        rw [← G.missed three]
        exact single_le_sum (s := univ) (f := fun k => (1-G.A i k)*G.weight k)
          (fun k _ => mul_nonneg (by have := G.zero_one i k; omega) (by have := C.binary k; omega))
          (mem_univ j)
      rw [y] at a; omega
    have := flat i; have := G.zero_one i j
    have cap : G.loss i ≤ G.countLow i := by
      have cc : G.countLow c = 0 := by have := (C.rows c).2.1; unfold weight at this; omega
      have xi : G.x p i = 0 := by unfold weight at x; omega
      have ex := G.clean_neighbourhood c cz cw i
      rw [xi] at ex
      have p1 (k) (_ : k ∈ univ) : G.A c k * G.E i k + G.E i k*G.weight k ≤ G.E i k := by
        have a : G.A c k*G.weight k ≤ G.countLow c := single_le_sum (s := univ)
          (f := fun t => G.A c t * G.weight t)
          (fun t _ => mul_nonneg (G.a0 _ _) (by have := C.binary t; omega)) (mem_univ k)
        rcases C.binary k with y|y <;> rcases G.zero_one c k with v|v <;>
          rw [y,v] at a ⊢ <;> have := G.E_nonneg i k <;> omega
      have h := sum_le_sum p1
      rw [sum_add_distrib] at h
      change _ + G.loss i ≤ G.w i at h
      linarith only [h,ex,r,three]
    omega
  have := flat i
  have := G.count_bound C three i
  omega

end Independent

private lemma projected (f : V → ℤ) (j : V) (xj : G.weight j = 0)
    (hf : ∀ i, f i = 1 → G.weight i = 1) (bin : ∀ i, f i = 0 ∨ f i = 1) :
    G.neighbours (G.deficitAction f) j - G.deficitAction (G.neighbours f) j =
      ((∑ i, f i) * (2-G.countLow j) + ∑ i, f i * G.countLow i) -
      3*G.neighbours f j - G.deficitAction f j := by
  have e (i : V) (_ : i ∈ univ) :
      (∑ k, G.A j k * (G.E k i * f i)) - (∑ k, G.E j k * (G.A k i * f i)) =
      (f i * (2-G.countLow j) + f i * G.countLow i) - 3*(G.A j i * f i) - G.E j i * f i := by
    rcases bin i with u|u
    · simp [u]
    have h := SplitRows.cross (G := G) i j (hf i u) xj
    simp_rw [fun k => G.E_symm k j,fun k => G.symm k j] at h
    simp only [u,mul_one]
    simp_rw [fun k => G.E_symm k i,fun k => G.symm k i,mul_comm (G.A j _) (G.E i _),
      mul_comm (G.E j _) (G.A i _)]
    rw [G.symm j i,G.E_symm j i] at h
    linarith only [h]
  have z := sum_congr (s₁ := univ) rfl e
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at z
  rw [sum_comm (f := fun i k => G.A j k * (G.E k i * f i)),
    sum_comm (f := fun i k => G.E j k * (G.A k i * f i))] at z
  simp only [← mul_sum] at z
  exact z

set_option maxHeartbeats 3200000 in
private lemma five_profile (hm : m = 9 ∨ m = 11) (t : G.T p = -5)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    m = 11 ∧ ∀ i, (G.weight i = 1 ∧ (G.w i = 6 ∨ G.w i = 8)) ∨
      (G.weight i = 0 ∧ (G.w i = 2 ∨ G.w i = 4)) := by
  have size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15 := by omega
  have H := G.two_degrees_of_positive_rows size floor
  have C : SplitRows G := ⟨H.1⟩
  have odd : Odd m := by rcases hm with u|u <;> rw [u] <;> decide
  let f := fun i => G.w i-2-2*G.weight i
  have sy : ∑ i, G.weight i = 5 := by rw [SplitRows.wt,t]; decide
  have sf : ∑ i, f i = 4*m-12 := by
    simp only [f,sum_sub_distrib,← mul_sum,sy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change G.W - _ - _ = _
    rw [C.total,t]; omega
  have fe (i : V) : f i = G.w i-2-2*G.weight i := rfl
  have pos (i : V) : 0 ≤ f i := by
    have := fe i
    have := (G.gap6_odd_deficit_parity odd i).1
    have := G.w_nonneg i
    rcases C.two i with u|u
    · have := H.2.2.2 i u; unfold weight at *; omega
    have := floor i u
    unfold weight at *
    omega
  have neig (i : V) : G.neighbours f i = G.neighbours G.w i - 2*G.deg i - 2*G.countLow i := by
    have b (j) : G.A i j * f j = G.A i j * G.w j - 2*G.A i j - 2*(G.A i j*G.weight j) := by
      unfold f; ring
    simp only [neighbours,b,sum_sub_distrib,← mul_sum,deg,countLow]
  have low (i : V) (x : G.weight i = 1) :
      G.w i = 4 ∨ G.w i = 6 ∨ G.w i = 8 := by
    have b : G.countLow i + 1 ≤ 5 := by
      have pt (j : V) (_ : j ∈ univ) :
          G.A i j * G.weight j + (if i = j then 1 else 0) ≤ G.weight j := by
        by_cases a : i = j
        · subst j; simp [x,G.loopless]
        rw [ite_eq_right a,add_zero]
        exact mul_le_of_le_one_left (by have := C.binary j; omega) (by have := G.zero_one i j; omega)
      have s := sum_le_sum pt
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),sy] at s
      exact s
    have := fe i; have := pos i; have := (C.rows i).2.1; omega
  have nl (i : V) (x : G.weight i = 1) :
      G.neighbours f i = 4*m+8 - 3*G.w i - 2*G.loss i := by
    obtain ⟨d,r,a⟩ := C.rows i
    rw [x] at d r a
    linarith only [neig i,d,r,a,t]
  have normal (i : V) (x : G.weight i = 0) :
      G.neighbours f i = 2*m+2 - 4*G.w i - 2*G.loss i ∧ (G.w i = 2 ∨ G.w i = 4 ∨ G.w i = 6) := by
    obtain ⟨d,r,a⟩ := C.rows i
    rw [x] at d r a
    have e : G.neighbours f i = 2*m+2 - 4*G.w i - 2*G.loss i := by
      linarith only [neig i,d,r,a,t]
    have b : 0 ≤ G.neighbours f i := sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (pos j)
    have := C.lossBounds i; have := pos i; have := fe i; have := (G.gap6_odd_deficit_parity odd i).1
    exact ⟨e,by omega⟩
  have sat (i : V) (x : G.weight i = 1) (w : G.w i = 4) :
      G.loss i = 4 ∧ ∀ j, 0 < f j → G.A i j = 1 := by
    have pt (j : V) (_ : j ∈ univ) : G.A i j * f j ≤ f j :=
      mul_le_of_le_one_left (pos j) (by have := G.zero_one i j; omega)
    have b : G.neighbours f i ≤ 4*m-12 := (sum_le_sum pt).trans sf.le
    have := nl i x; have := C.lossBounds i
    refine ⟨by omega,?_⟩
    intro j h
    have s : ∑ j, f j ≤ G.neighbours f i := by omega
    have q := equal_terms pt s (mem_univ j)
    rcases G.zero_one i j with u|u
    · simp [u] at q; omega
    exact u
  let M := fun i => if G.weight i = 1 ∧ G.w i = 4 then (1:ℤ) else 0
  have mb (i) : M i = 0 ∨ M i = 1 := by unfold M; split <;> omega
  have ml (i) (mi : M i = 1) : G.weight i = 1 ∧ G.w i = 4 := by simpa [M] using mi
  have large : ∃ j, G.weight j = 0 ∧ 4 ≤ G.w j := by
    by_contra! no
    have ub (i) (_ : i ∈ univ) : f i ≤ 4*G.weight i := by
      have := fe i
      rcases C.binary i with u|u
      · have := low i u; omega
      have := (normal i u).2; have := no i u; omega
    have b := sum_le_sum ub
    rw [sf,← mul_sum,sy] at b
    omega
  obtain ⟨v,xv,wv⟩ := large
  have count (j) (x : G.weight j = 0) (w : G.w j = 4) :
      G.countLow j = 3 := by have := (C.rows j).2.1; omega
  by_cases one : ∃ i, M i = 1
  case neg =>
    push Not at one
    have act (j) : 2*G.countLow j ≤ G.neighbours f j := by
      have l (i) (_ : i ∈ univ) : 2*(G.A j i*G.weight i) ≤ G.A j i*f i := by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (G.a0 j i)
        rcases C.binary i with u|u
        · have a := one i
          simp [M,u] at a
          have := low i u; have := fe i; omega
        rw [u,mul_zero]; exact pos i
      have a := sum_le_sum l
      rw [← mul_sum] at a
      exact a
    have := act v; have := normal v xv; have := C.lossBounds v; have := (C.rows v).2.1
    refine ⟨by omega,fun i => ?_⟩
    rcases C.binary i with x|x
    · have a := one i
      simp [M,x] at a
      have := low i x
      omega
    have := act i; have := normal i x; have := C.lossBounds i; have := (C.rows i).2.1
    omega
  exfalso
  have lower : 3 ≤ ∑ j, M j := by
    obtain ⟨i,hi⟩ := one
    obtain ⟨x,w⟩ := ml i hi
    have pt (j) (_ : j ∈ univ) : G.weight j ≤ M j + G.A i j*G.weight j := by
      rcases C.binary j with y|y
      · by_cases a : G.w j = 4
        · simp [M,y,a,G.a0 i j]
        have e := (sat i x w).2 j (by have := low j y; have := fe j; omega)
        simp [M,y,a,e]
      simp [M,y]
    have b := sum_le_sum pt
    rw [sy,sum_add_distrib] at b
    change 5 ≤ _ + G.countLow i at b
    have := (C.rows i).2.1; omega
  have cover (j) (x : G.weight j = 0) (w : 4 ≤ G.w j) (i) : M i ≤ G.A j i*G.weight i := by
    rcases mb i with u|u
    · rw [u]; exact mul_nonneg (G.a0 _ _) (by have := C.binary i; omega)
    obtain ⟨y,d⟩ := ml i u
    rw [G.symm,(sat i y d).2 j (by have := fe j; omega),y,u,one_mul]
  have highBound : ∑ i, M i ≤ 4 := by
    have b := sum_le_sum (s := univ) fun i _ => cover v xv wv i
    change _ ≤ G.countLow v at b
    have := (normal v xv).2; have := (C.rows v).2.1; omega
  have big (j) (x : G.weight j = 0) (w : G.w j = 4) (i) : G.A j i * G.weight i = M i :=
    (equal_terms (s := univ) (fun i _ => cover j x (by omega) i)
      (show G.countLow j ≤ ∑ i, M i by rw [count j x w]; exact lower) (mem_univ i)).symm
  have heavyBound (i : V) (x : G.weight i = 1) (u : G.w i ≠ 4) :
      G.neighbours f i ≤ 4 := by
    have pt (j : V) (_ : j ∈ univ) :
        G.A i j * f j ≤ 4*G.weight j - 4*M j - (if i = j then 4 else 0) := by
      by_cases a : i = j
      · subst j; simp [M,u,G.loopless,x]
      rw [ite_eq_right a,sub_zero]
      rcases C.binary j with b|b
      · have := low j b; have := fe j
        rcases G.zero_one i j with l|l <;> rw [l] <;> unfold M <;> split <;> omega
      rcases (normal j b).2 with e|e|e
      · have : f j = 0 := by have := fe j; omega
        simp [M,b,this]
      · have k := big j b e i
        simp [M,x,u,G.symm j i] at k
        simp [k,M,b]
      have a : G.A j i*f i ≤ G.neighbours f j :=
        single_le_sum (s := univ) (f := fun k => G.A j k*f k)
          (fun k _ => mul_nonneg (G.a0 _ _) (pos k)) (mem_univ i)
      rw [G.symm j i] at a
      have := (normal j b).1; have := C.lossBounds j
      have := low i x; have := fe i
      simp only [M,b,zero_ne_one,false_and,ite_false]
      rcases G.zero_one i j with u|u <;> rw [u] at a ⊢ <;> omega
    have s := sum_le_sum pt
    simp only [sum_sub_distrib,← mul_sum,sy,sum_ite_eq,mem_univ,ite_true] at s
    unfold neighbours; linarith only [s,lower]
  have m9 : (m:ℤ) = 9 := by
    by_contra h9
    have e (i) : M i = G.weight i := by
      rcases C.binary i with x|x
      · have w : G.w i = 4 := by
          by_contra no
          have := heavyBound i x no; have := nl i x; have := low i x; have := C.lossBounds i
          omega
        simp [M,x,w]
      simp [M,x]
    simp only [e,sy] at highBound
    omega
  have sm : ∑ i, M i = 3 := by
    have a := sum_le_sum (s := univ) fun i _ => cover v xv wv i
    change _ ≤ G.countLow v at a
    have := normal v xv; have := C.lossBounds v; have := (C.rows v).2.1
    have nn : 0 ≤ G.neighbours f v := sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (pos j)
    omega
  have normal9 (j) (x : G.weight j = 0) : G.w j = 2 ∨ G.w j = 4 := by
    have := normal j x; have := C.lossBounds j
    have nn : 0 ≤ G.neighbours f j := sum_nonneg fun k _ => mul_nonneg (G.a0 _ _) (pos k)
    omega
  have heavyW (i : V) (x : G.weight i = 1) (u : G.w i ≠ 4) : G.w i = 8 := by
    have := heavyBound i x u; have := nl i x; have := low i x; have := C.lossBounds i; omega
  have rl (i) (x : G.weight i = 1) : G.loss i = G.w i := by
    by_cases w : G.w i = 4
    · rw [(sat i x w).1,w]
    have := heavyBound i x w; have := nl i x; have := heavyW i x w; have := C.lossBounds i; omega
  have sd : (∑ i, G.weight i * G.countLow i) = 14 := by
    have e (i : V) : G.weight i * G.countLow i = 4*G.weight i - 2*M i := by
      have := (C.rows i).2.1
      rcases C.binary i with u|u
      · by_cases w : G.w i = 4
        · have d : G.countLow i = 2 := by omega
          simp [M,u,w,d]
        have := heavyW i u w
        have d : G.countLow i = 4 := by omega
        simp [M,u,w,d]
      simp [M,u]
    simp only [e,sum_sub_distrib,← mul_sum,sy,sm]
    decide
  have lowZero (i j) (x : G.weight i = 1) (z : G.weight j = 0) : G.E i j = 0 := by
    have a := equal_terms (s := univ) (f := fun k => G.E i k*G.weight k)
      (g := G.E i) (fun k _ => mul_le_of_le_one_right (G.E_nonneg i k)
        (by have := C.binary k; omega)) (show G.w i ≤ G.loss i by rw [rl i x]) (mem_univ j)
    simpa [z] using a.symm
  have loss (j) (z : G.weight j = 0) : G.loss j = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases C.binary i with x|x
    · rw [G.E_symm,lowZero i j x z,zero_mul]
    rw [x,mul_zero]
  let D := univ.filter fun i => G.weight i = 0 ∧ G.w i = 2
  have mem (i) : i ∈ D ↔ G.weight i = 0 ∧ G.w i = 2 := by simp [D]
  have card : D.card = 36 := by
    have pt (i) (_ : i ∈ univ) : (if i ∈ D then (2:ℤ) else 0) =
        4-G.w i + 4*(G.weight i-M i) := by
      simp only [mem]
      rcases C.binary i with a|a
      · by_cases w : G.w i = 4
        · norm_num [M,a,w]
        norm_num [M,a,heavyW i a w]
      rcases normal9 i a with w|w <;> norm_num [M,a,w]
    have b := sum_congr (s₁ := univ) rfl pt
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sy,sm] at b
    have a : ∑ i, G.w i = 132 := by change G.W = _; rw [C.total]; omega
    omega
  have closed (i) (hi : i ∈ D) (j) (hj : j ∉ D) : G.E i j = 0 := by
    obtain ⟨xi,wi⟩ := (mem i).mp hi
    rw [G.E_symm]
    rcases C.binary j with x|x
    · exact lowZero j i x xi
    have w := (normal9 j x).resolve_left (fun u => hj ((mem j).mpr ⟨x,u⟩))
    have a := G.projected G.weight j x (fun _ h => h) (fun k => (C.binary k).symm)
    change G.neighbours G.loss j - G.deficitAction G.countLow j =
      ((∑ k, G.weight k) * (2-G.countLow j) + ∑ k, G.weight k * G.countLow k) -
      3*G.countLow j - G.loss j at a
    rw [sy,sd,count j x w,loss j x] at a
    have u (k) (_ : k ∈ univ) : G.E j k*G.countLow k ≤ 3*G.E j k := by
      rcases C.binary k with y|y
      · rw [G.E_symm,lowZero k j y x]; simp
      have := normal9 k y; have := (C.rows k).2.1
      linarith only [mul_le_mul_of_nonneg_left (show G.countLow k ≤ 3 by omega) (G.E_nonneg j k)]
    have b : 4*G.countLow j ≤ G.neighbours G.loss j := by
      unfold countLow; rw [mul_sum]
      apply sum_le_sum
      intro k _
      rcases C.binary k with y|y
      · rw [rl k y,y]; have := low k y
        linarith only [mul_le_mul_of_nonneg_left (show 4 ≤ G.w k by omega) (G.a0 j k)]
      rw [y]; linarith only [mul_nonneg (G.a0 j k) (C.lossBounds k).1]
    have rev : (∑ k, 3*G.E j k) ≤ G.deficitAction G.countLow j := by
      rw [← mul_sum]; change 3*G.w j ≤ _
      rw [count j x w] at b; omega
    have q := equal_terms u rev (mem_univ i)
    rw [show G.countLow i = 2 by have := (C.rows i).2.1; omega] at q
    omega
  have a := G.gap6_cycle_bound (by omega) D (fun i hi =>
    ⟨by have := (mem i).mp hi; unfold weight at this; omega,((mem i).mp hi).2⟩) closed
  dsimp only at a
  rw [card,t,m9] at a
  norm_num at a

theorem forty_nine_five_exclusion (hm : m = 9) (t : G.T p = -5)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) : False := by
  have := (G.five_profile (.inl hm) t floor).1
  omega

section FortyNine
private def centre (i : V) := if G.weight i = 1 ∧ G.w i = 6 then (1:ℤ) else 0
private def middle (i : V) := if G.weight i = 0 ∧ G.w i = 4 then (1:ℤ) else 0
private def topRow (i : V) := if G.weight i = 0 ∧ G.w i = 6 then (1:ℤ) else 0
private def topCount := ∑ i, G.topRow i
private def internalLow := ∑ i, G.weight i * G.loss i

structure PathRows (G : BookGraph (4*m+13) m (m+6)) : Prop extends SplitRows G where
  hm : m = 9
  three : G.T p = -3
  pos : ∀ i, G.x p i = 0 → G.w i ≠ 0

namespace PathRows
variable {G : BookGraph (4*m+13) m (m+6)} (P : PathRows G)
include P

private lemma sy : ∑ i, G.weight i = 3 := by rw [SplitRows.wt,P.three]; decide
private lemma wt (i) : G.w i = 2*G.weight i+2*G.countLow i := by
  linarith only [(P.toSplitRows.rows i).2.1,P.three]
private lemma deg (i) : G.deg i = 23-G.weight i := by
  rw [(P.toSplitRows.rows i).1]; have := P.hm; omega
private lemma low (i) (x : G.weight i = 1) :
    G.w i = 4 ∧ G.countLow i = 1 ∨ G.w i = 6 ∧ G.countLow i = 2 := by
  have a := G.three_low_nonisolated (.inr (.inl P.hm)) P.three P.pos i
    (by unfold weight at x; omega)
  have := G.count_bound P.toSplitRows P.three i; have := P.wt i; omega
private lemma norm (i) (x : G.weight i = 0) :
    G.w i = 2 ∧ G.countLow i = 1 ∨ G.w i = 4 ∧ G.countLow i = 2 ∨
    G.w i = 6 ∧ G.countLow i = 3 := by
  have := G.count_bound P.toSplitRows P.three i
  have := P.pos i (by unfold weight at x; omega)
  have := G.w_nonneg i; have := P.wt i; omega
private lemma sc : ∑ i, G.centre i = 1 := by
  have e := evenDouble (fun i j => G.weight i * (G.A i j * G.weight j))
    (fun i j => by rw [G.symm j i]; ring) (fun i => by simp [G.loopless])
  have t (i) : ∑ j, G.weight i * (G.A i j * G.weight j) = G.weight i + G.centre i := by
    rw [← mul_sum]
    change G.weight i*G.countLow i = _
    rcases P.toSplitRows.binary i with x|x
    · rcases P.low i x with ⟨w,c⟩|⟨w,c⟩ <;> norm_num [centre,x,w,c]
    simp [centre,x]
  simp only [t,sum_add_distrib,P.sy] at e
  have b (i) (_ : i ∈ univ) : G.centre i ≤ G.weight i := by
    unfold centre; have := P.toSplitRows.binary i; split <;> omega
  have u := sum_le_sum b
  rw [P.sy] at u
  have nn : 0 ≤ ∑ i, G.centre i := sum_nonneg fun _ _ => by unfold centre; split <;> decide
  have := Int.even_iff.mp e
  by_contra! h
  have eq (i) := equal_terms b (by rw [P.sy]; omega) (mem_univ i)
  apply G.triangle_exclusion P.hm P.three P.pos
  intro i x
  have a := eq i
  simpa [centre,weight,x] using a

private lemma bits (i) :
    0 ≤ G.centre i ∧ G.centre i ≤ G.weight i ∧
    0 ≤ G.middle i ∧ 0 ≤ G.topRow i ∧ G.weight i + G.middle i + G.topRow i ≤ 1 ∧
    G.countLow i = 1+G.centre i+G.middle i+2*G.topRow i ∧
    (G.topRow i = 1 ↔ G.countLow i = 3) ∧ (G.topRow i = 1 ∨ G.topRow i = 0) ∧
    (G.middle i = 1 ∨ G.middle i = 0) := by
  rcases P.toSplitRows.binary i with x|x
  · rcases P.low i x with ⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
  rcases P.norm i x with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]

private lemma st : ∑ i, G.weight i*G.countLow i = 4 := by
  have a (i) : G.weight i*G.countLow i = G.weight i+G.centre i := by
    rcases P.toSplitRows.binary i with x|x <;> rw [x] <;> have := P.bits i <;> omega
  rw [sum_congr rfl (fun i _ => a i),sum_add_distrib,P.sy,P.sc]; decide

private lemma sm : ∑ i, G.middle i = 16-2*G.topCount := by
  have e := G.exchange G.weight (fun _ => 1)
  have a (i) : G.weight i * G.neighbours (fun _ => 1) i = 22*G.weight i := by
    rw [show G.neighbours (fun _ => 1) i = G.deg i by simp [neighbours,BookGraph.deg],P.deg]
    rcases P.toSplitRows.binary i with x|x <;> rw [x] <;> decide
  have t (i) := (P.bits i).2.2.2.2.2.1
  simp only [a,one_mul,← mul_sum,P.sy] at e
  change _ = ∑ i, G.countLow i at e
  simp only [t,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    P.sc,← mul_sum] at e
  have := P.hm
  unfold topCount; omega

private lemma balance : G.internalLow = 20-2*G.topCount := by
  have l (i) : G.weight i * G.neighbours G.w i =
      88*G.weight i - 4*(G.weight i*G.countLow i) - 2*(G.weight i*G.loss i) := by
    rcases P.toSplitRows.binary i with x|x
    · have a := (P.toSplitRows.rows i).2.2
      rw [x] at a ⊢
      linarith only [a,P.wt i,x,P.three,show (m:ℤ)=9 by have := P.hm; omega]
    simp [x]
  have r (i) : G.w i * G.countLow i =
      2+2*G.weight i+8*G.centre i+6*G.middle i+16*G.topRow i := by
    rcases P.toSplitRows.binary i with x|x
    · rcases P.low i x with ⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
    rcases P.norm i x with ⟨w,t⟩|⟨w,t⟩|⟨w,t⟩ <;> norm_num [x,w,t,centre,middle,topRow]
  have a := SplitRows.symmetric (G := G) G.w
  simp only [l,r,sum_sub_distrib,sum_add_distrib,← mul_sum,P.sy,P.sc,P.sm,P.st,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  change _ - 2*G.internalLow = _ + 16*G.topCount at a
  have := P.hm; omega

private lemma normalAction (i) (x : G.weight i = 0) :
    G.neighbours G.centre i + G.neighbours G.middle i + 2*G.neighbours G.topRow i =
      13-4*G.countLow i-G.loss i := by
  have e (j) : G.A i j*G.w j = 2*G.A i j + 2*(G.A i j*G.weight j) +
      2*(G.A i j*G.centre j)+2*(G.A i j*G.middle j)+4*(G.A i j*G.topRow j) := by
    rw [P.wt,(P.bits j).2.2.2.2.2.1]; ring
  have a : G.neighbours G.w i = 2*G.deg i + 2*G.countLow i +
      2*G.neighbours G.centre i + 2*G.neighbours G.middle i + 4*G.neighbours G.topRow i := by
    simp only [neighbours,e,sum_add_distrib,← mul_sum,BookGraph.deg,countLow]
  have b := (P.toSplitRows.rows i).2.2
  rw [x] at b
  linarith only [a,b,P.wt i,x,P.deg i,P.three,show (m:ℤ)=9 by have := P.hm; omega]

private lemma ac (i) : 0 ≤ G.neighbours G.centre i ∧ G.neighbours G.centre i ≤ 1 :=
  ⟨sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (P.bits j).1,
   (sum_le_sum (s := univ) fun j _ => mul_le_of_le_one_left (P.bits j).1
     (by have := G.zero_one i j; omega)).trans P.sc.le⟩

private lemma am (i) : 0 ≤ G.neighbours G.middle i :=
  sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (by have := P.bits j; omega)

private lemma ah (i) : 0 ≤ G.neighbours G.topRow i :=
  sum_nonneg fun j _ => mul_nonneg (G.a0 _ _) (by have := P.bits j; omega)

private lemma top (i) (h : G.topRow i = 1) :
    G.weight i = 0 ∧ G.loss i = 0 ∧ G.neighbours G.topRow i = 0 ∧ G.neighbours G.middle i = 0 ∧
    ∀ j, G.weight j = 1 → G.A i j = 1 := by
  have b := P.bits i
  have x : G.weight i = 0 := by omega
  have c : G.countLow i = 3 := by omega
  have full (j) (y : G.weight j = 1) : G.A i j = 1 := by
    have e := equal_terms (s := univ) (f := fun k => G.A i k*G.weight k)
      (g := G.weight) (fun k _ => mul_le_of_le_one_left
        (by have := P.bits k; omega) (by have := G.zero_one i k; omega))
      (show (∑ k, G.weight k) ≤ G.countLow i by rw [P.sy,c]) (mem_univ j)
    rw [y] at e; omega
  have a : G.neighbours G.centre i = 1 := by
    rw [← P.sc]
    refine sum_congr rfl fun j _ => ?_
    by_cases z : G.centre j = 0
    · rw [z,mul_zero]
    rw [full j (by have := P.bits j; omega),one_mul]
  have := P.normalAction i x; have := P.am i; have := P.ah i; have := P.toSplitRows.lossBounds i
  exact ⟨x,by omega,by omega,by omega,full⟩

private lemma factored (i) :
    G.neighbours G.topRow i ≤ G.topCount*G.weight i +
        4*(1-G.weight i-G.middle i-G.topRow i) ∧
    G.topCount^2*G.weight i + 7*(G.neighbours G.topRow i - G.topCount*G.weight i) -
        12*(1-G.weight i-G.middle i-G.topRow i) ≤ G.neighbours G.topRow i^2 ∧
    (G.middle i = 1 → G.neighbours G.topRow i = 0) := by
  have b := P.bits i
  rcases P.toSplitRows.binary i with x|x
  · have eq : G.neighbours G.topRow i = G.topCount := by
      refine sum_congr rfl fun j _ => ?_
      rcases (P.bits j).2.2.2.2.2.2.2.1 with h|h
      · rw [G.symm,(P.top j h).2.2.2.2 i x,one_mul]
      rw [h,mul_zero]
    rw [eq,x,show G.middle i = 0 by omega,show G.topRow i = 0 by omega]
    simp
  have sm (h : G.middle i = 1) : G.neighbours G.topRow i = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rcases (P.bits j).2.2.2.2.2.2.2.1 with t|t
    · have a : G.A j i*G.middle i ≤ G.neighbours G.middle j :=
        single_le_sum (s := univ) (f := fun k => G.A j k*G.middle k)
          (fun k _ => mul_nonneg (G.a0 _ _) (by have := P.bits k; omega)) (mem_univ i)
      rw [(P.top j t).2.2.2.1,h,G.symm] at a
      rw [show G.A i j = 0 by have := G.a0 i j; omega,zero_mul]
    rw [t,mul_zero]
  refine ⟨?_,?_,sm⟩
  · have := P.normalAction i x; have := P.toSplitRows.lossBounds i
    have := P.ac i; have := P.am i
    have := P.norm i x
    have a (h : G.topRow i = 1) := (P.top i h).2.2.1
    rw [x]; omega
  by_cases z : G.middle i = 1
  · rw [x,z,sm z,show G.topRow i = 0 by omega]; simp
  by_cases h : G.topRow i = 1
  · rw [x,h,(P.top i h).2.2.1,show G.middle i = 0 by omega]; simp
  rw [x,show G.topRow i = 0 by omega,show G.middle i = 0 by omega]
  rcases show G.neighbours G.topRow i ≤ 3 ∨ 4 ≤ G.neighbours G.topRow i by omega with a|a <;>
    nlinarith

private lemma projection (i) (x : G.weight i = 0) :
    G.neighbours G.loss i = G.deficitAction G.countLow i +
      10-6*G.countLow i-G.loss i := by
  have a := G.projected G.weight i x (fun _ t => t) (fun j => (P.toSplitRows.binary j).symm)
  change G.neighbours G.loss i - G.deficitAction G.countLow i =
    ((∑ k, G.weight k) * (2-G.countLow i) + ∑ k, G.weight k * G.countLow k) -
    3*G.countLow i - G.loss i at a
  rw [P.sy,P.st] at a
  linarith

private lemma topDeficit (i) (h : G.topRow i = 1) :
    G.internalLow ≤ 10 ∧ G.internalLow-4 ≤ G.deficitAction G.topRow i := by
  obtain ⟨x,l,_,_,full⟩ := P.top i h
  have lower : G.internalLow ≤ G.neighbours G.loss i := by
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (P.toSplitRows.lossBounds j).1
    rcases P.toSplitRows.binary j with y|y
    · rw [full j y,y]
    rw [y]; exact G.a0 _ _
  have bound : G.deficitAction G.countLow i ≤ 2*G.w i + G.deficitAction G.topRow i := by
    unfold deficitAction w; rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have c : G.countLow j ≤ 2+G.topRow j := by have := P.bits j; omega
    linarith only [mul_le_mul_of_nonneg_left c (G.E_nonneg i j)]
  have up : G.deficitAction G.topRow i ≤ G.w i :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (G.E_nonneg i j) (by have := P.bits j; omega)
  have := P.projection i x
  have := P.bits i
  have := P.wt i
  omega

private lemma topNumber : G.topCount = 7 := by
  have sum : ∑ i, G.neighbours G.topRow i = 23*G.topCount := by
    have a := G.exchange (fun _ => 1) G.topRow
    have e (i) : G.topRow i*G.neighbours (fun _ => 1) i = 23*G.topRow i := by
      rw [show G.neighbours (fun _ => 1) i = G.deg i by simp [neighbours,BookGraph.deg],P.deg]
      rcases (P.bits i).2.2.2.2.2.2.2.1 with h|h
      · rw [(P.top i h).1]; ring
      rw [h]; ring
    simp only [one_mul,e,← mul_sum] at a
    exact a
  have topSum : ∑ i, G.topRow i = G.topCount := rfl
  have hi := sum_le_sum (s := univ) fun i _ => (P.factored i).1
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,P.sy,P.sm,topSum,sum] at hi
  have mm := P.hm
  have upper : G.topCount ≤ 7 := by omega
  have nonzero : G.topCount ≠ 0 := by
    intro z
    have cap (i) (_ : i ∈ univ) : G.weight i * G.loss i ≤ G.weight i * G.w i :=
      mul_le_mul_of_nonneg_left (P.toSplitRows.lossBounds i).2 (by have := P.bits i; omega)
    have t (i) : G.weight i * G.w i = 4*G.weight i+2*G.centre i := by
      rcases P.toSplitRows.binary i with x|x
      · rcases P.low i x with ⟨a,_⟩|⟨a,_⟩ <;> norm_num [x,a,centre]
      simp [centre,x]
    have a := sum_le_sum cap
    simp only [t,sum_add_distrib,← mul_sum,P.sy,P.sc] at a
    change G.internalLow ≤ _ at a
    have := P.balance
    omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.topRow i ≠ 0 from nonzero)
  have lb := (P.topDeficit i (by have := P.bits i; omega)).1
  have middle := P.balance
  have b (j) (_ : j ∈ univ) : G.topRow j * G.neighbours (G.neighbours G.topRow) j ≤
      (15*G.topCount-6)*G.topRow j := by
    rcases (P.bits j).2.2.2.2.2.2.2.1 with h|h
    · have a := G.secondAction G.topRow 0 (fun k v => by have := P.bits k; omega) j
      obtain ⟨x,_,u,_⟩ := P.top j h
      rw [topSum,h,x,u,show (m:ℤ)=9 by omega] at a
      rw [h]
      have := (P.topDeficit j h).2
      linarith only [a,this,middle]
    rw [h]; simp
  have lower := sum_le_sum (s := univ) fun j _ => (P.factored j).2.1
  have u := sum_le_sum b
  rw [G.exchange,← mul_sum,topSum] at u
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,P.sy,P.sm,topSum,sum,pow_two] at lower
  have he : G.topCount = 5 ∨ G.topCount = 6 ∨ G.topCount = 7 := by omega
  rcases he with a|a|a <;> rw [a] at lower <;> rw [a] at u <;> omega

private lemma impossible : False := by
  have sm : ∑ i, G.middle i = 2 := by rw [P.sm,P.topNumber]; decide
  have inside : ∑ i, G.weight i * G.loss i = 6 := by
    change G.internalLow = _
    rw [P.balance,P.topNumber]; decide
  have cap (i) (x : G.weight i = 1) : G.loss i ≤ 3 := by
    have pt (j) (_ : j ∈ univ) :
        G.E i j*G.weight j + (if i = j then G.loss j else 0) ≤ G.weight j*G.loss j := by
      by_cases ne : i = j
      · subst j; simp [x,G.ed]
      have a : G.E j i*G.weight i ≤ G.loss j :=
        single_le_sum (s := univ) (f := fun k => G.E j k*G.weight k)
          (fun k _ => mul_nonneg (G.E_nonneg _ _) (by have := P.bits k; omega)) (mem_univ i)
      rw [G.E_symm,x,mul_one] at a
      rw [ite_eq_right ne,add_zero,mul_comm (G.weight j)]
      exact mul_le_mul_of_nonneg_right a (by have := P.bits j; omega)
    have t := sum_le_sum pt
    rw [sum_add_distrib,inside,sum_ite_eq,ite_eq_left (mem_univ i)] at t
    change G.loss i + G.loss i ≤ 6 at t; omega
  have mid (i) (h : G.middle i = 1) :
      G.weight i = 0 ∧ G.countLow i = 2 ∧ G.w i = 4 ∧
      4-G.loss i ≤ G.neighbours G.middle i ∧ 3 ≤ G.loss i := by
    have b := P.bits i
    have x : G.weight i = 0 := by omega
    have ac := P.ac i
    have a := P.normalAction i x
    have ah := (P.factored i).2.2 h
    have t (j) (_ : j ∈ univ) :
        G.A i j*G.middle j+(if i = j then 1 else 0) ≤ G.middle j := by
      by_cases ne : i = j
      · subst j; simp [h,G.loopless]
      rw [ite_eq_right ne,add_zero]
      exact mul_le_of_le_one_left (by have := P.bits j; omega) (by have := G.zero_one i j; omega)
    have u := sum_le_sum t
    rw [sm,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i)] at u
    change G.neighbours G.middle i + 1 ≤ 2 at u
    have := P.wt i
    omega
  obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.middle i ≠ 0 by omega)
  obtain ⟨x,c,w,b,_⟩ := mid i (by have := P.bits i; omega)
  have pt (j) (_ : j ∈ univ) :
      G.weight j*G.loss j - 3*G.weight j + 3*(G.A i j*G.weight j) +
      3*(G.A i j*G.middle j) ≤ G.A i j*G.loss j := by
    have h := P.bits j
    rcases P.toSplitRows.binary j with y|y
    · have l := cap j y
      rw [y,show G.middle j = 0 by omega]
      rcases G.zero_one i j with u|u <;> rw [u] <;> omega
    rw [y]
    have := P.toSplitRows.lossBounds j
    have := mid j
    rcases G.zero_one i j with u|u <;> rw [u] <;> omega
  have l := sum_le_sum pt
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,inside,P.sy] at l
  change 6-3*3+3*G.countLow i+3*G.neighbours G.middle i ≤ G.neighbours G.loss i at l
  have ub : G.deficitAction G.countLow i ≤ 3*G.w i - G.loss i := by
    unfold deficitAction BookGraph.w loss
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (G.count_bound P.toSplitRows P.three j) (G.E_nonneg i j)]
  have := P.projection i x
  have := P.toSplitRows.lossBounds i
  omega
end PathRows

theorem forty_nine_clean (hm : m = 9) : ∃ i, G.x p i = 0 ∧ G.w i = 0 := by
  by_contra! floor
  obtain ⟨two,t,_⟩ := G.two_degrees_of_positive_rows (by omega) floor
  rcases t with h|h|h
  · exact PathRows.impossible (G := G) ⟨⟨two⟩,hm,h,floor⟩
  · exact G.forty_nine_five_exclusion hm h floor
  exact G.forty_nine_seven_exclusion hm h floor

end FortyNine
theorem clean_normal_capacity (c : V) (x : G.x p c = 0) (z : G.w c = 0)
    (i : V) (xi : G.x p i = 0) :
    2*(∑ j, G.A c j * G.E i j) = G.w i ∧ ∀ j, 2*G.E i j ≤ G.w i := by
  have eq : 2*(∑ j, G.A c j * G.E i j) = G.w i := by
    simpa [xi] using G.clean_neighbourhood c x z i
  refine ⟨eq,fun j => ?_⟩
  have left := single_le_sum (s := univ) (f := fun k => G.A c k * G.E i k)
    (fun k _ => mul_nonneg (G.a0 _ _) (G.E_nonneg _ _)) (mem_univ j)
  have right := single_le_sum (s := univ) (f := fun k => G.E i k-G.A c k * G.E i k)
    (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg _ _)
      (by have := G.zero_one c k; omega))) (mem_univ j)
  rw [sum_sub_distrib] at right
  change _ ≤ G.w i - _ at right
  rcases G.zero_one c j with u|u <;> rw [u] at left right <;> linarith only [left,right,eq]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
