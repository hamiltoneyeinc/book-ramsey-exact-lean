module
public import LeapsInBounds.Proofs.BookRamsey915.Reduction
public import LeapsInBounds.Proofs.BookRamsey915.Projection

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open scoped Classical
def units := univ.filter fun i => G.x 23 i = 0 ∧ G.w i = 2
def hits := G.units.filter fun i => ∃ j ∈ G.units, G.E j i ≠ 0

lemma wmax49 (i : V) : G.w i ≤ 16 := by
  have v := G.missed_weight rfl i i
  rw [G.loopless] at v
  have r := G.row i
  have l := G.range_low rfl i
  have t := G.odd_loss_bound rfl
  change _ ∨ (9 = 9 ∧ -G.T 23 ≤ 13) at t
  norm_num at r v
  rcases l with h|h|h <;> rw [h] at r v <;> norm_num at r v <;> omega

lemma clean_zero49 {i : V} (hi : i ∈ G.cleans) (j : V) : G.E i j = 0 :=
  (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E i)
    (fun k _ => G.E_nonneg i k)).mp (mem_filter.mp hi).2.2 _ (mem_univ j)

private lemma opposite {i : V} (h : i ∈ G.hits) :
    ∃ k, k ∉ G.cleans ∧ k ≠ i ∧ ∀ a ∈ G.cleans, G.A a i + G.A a k = 1 := by
  obtain ⟨j,hj,e⟩ := (mem_filter.mp h).2
  obtain ⟨x,w⟩ := (mem_filter.mp hj).2
  obtain ⟨a,u,v⟩ := G.forty_nine_clean rfl
  have cap := (G.clean_normal_capacity a u v j x).2 i
  have ei : G.E j i = 1 := by have := G.E_nonneg j i; omega
  obtain ⟨k,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show
      (∑ k, (G.E j k - if i = k then 1 else 0)) ≠ 0 by
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]
    change G.w j - 1 ≠ 0; omega)
  have ne : k ≠ i := by rintro rfl; simp [ei] at nz
  simp only [ite_eq_right ne.symm,sub_zero] at nz
  have ek : G.E j k = 1 := by
    have := (G.clean_normal_capacity a u v j x).2 k
    have := G.E_nonneg j k; omega
  have row : ∀ l, G.E j l = (if i = l then 1 else 0) + (if k = l then 1 else 0) := by
    intro l
    symm
    refine sat (g := G.E j) (f := fun t => (if i = t then 1 else 0) +
      (if k = t then 1 else 0)) ?_ ?_ l
    · intro t
      by_cases it : i = t
      · subst t; simp [ne,ei]
      rw [ite_eq_right it,zero_add]
      split
      · subst t; exact ek.ge
      exact G.E_nonneg j t
    rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)]
    exact w.le
  refine ⟨k,fun hk => nz (by rw [G.E_symm,G.clean_zero49 hk]),ne,?_⟩
  intro t ht
  obtain ⟨tx,tw⟩ := (mem_filter.mp ht).2
  have z := (G.clean_normal_capacity t tx tw j x).1
  simp only [row,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at z
  omega

private def fee : I → ℤ
  | none => if G.thin = ∅ then 0 else 145
  | some i => (if i ∈ G.thin then 61 else 0) + (if i ∈ G.hits then 45 else 0)

private def gap (i : I) : ℤ :=
  if G.fee i = 0 then 0 else if i = none then 125 else G.fee i

private lemma costCap (i j : I) (ne : i ≠ j) :
    G.gap i ≤ 113 - 16 * G.borderedAdjacency i i - 4 * G.borderedDeficit i i -
      4 * G.borderedDeficit i j := by
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j =>
      have d : G.borderedDeficit none (some j) = G.low j := rfl
      have := G.range_low rfl j
      rw [d,show G.borderedAdjacency none none = -2 from rfl,
        show G.borderedDeficit none none = 3 from rfl]
      unfold gap; split <;> norm_num <;> omega
  | some i =>
    have ub : G.borderedDeficit (some i) j ≤ G.w i := by
      cases j with
      | none =>
        change G.low i ≤ G.w i
        have := G.levels rfl i; omega
      | some j =>
        rw [(G.entries i j).2,ite_eq_right (show i ≠ j by simpa using ne),sub_zero]
        exact single_le_sum (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ _)
    have cap (x : G.x 23 i = 0) : 2*G.borderedDeficit (some i) j ≤ G.w i := by
      cases j with
      | none =>
        change 2 * -G.x 23 i ≤ _
        rw [x]; have := G.w_nonneg i; omega
      | some j =>
        rw [(G.entries i j).2,ite_eq_right (show i ≠ j by simpa using ne),sub_zero]
        obtain ⟨a,u,v⟩ := G.forty_nine_clean rfl
        exact (G.clean_normal_capacity a u v i x).2 j
    have t : i ∈ G.thin → G.x 23 i = -1 ∧ G.w i = 2 := fun h => (mem_filter.mp h).2
    have y : i ∈ G.hits → G.x 23 i = 0 ∧ G.w i = 2 :=
      fun h => (mem_filter.mp (mem_filter.mp h).1).2
    rw [(G.border_diag i).1,(G.border_diag i).2]
    have w := G.wmax49 i
    have l := G.range_low rfl i
    change -G.x 23 i = 0 ∨ -G.x 23 i = 1 ∨ -G.x 23 i = 2 at l
    have tri : (G.gap (some i) = 0) ∨
        (G.gap (some i) = 61 ∧ G.x 23 i = -1 ∧ G.w i = 2) ∨
        (G.gap (some i) = 45 ∧ G.x 23 i = 0 ∧ G.w i = 2) := by
      by_cases it : i ∈ G.thin
      · have := t it
        have nh : i ∉ G.hits := by intro hi; have := y hi; omega
        norm_num [gap,fee,it,nh,this]
      by_cases ih : i ∈ G.hits
      · have := y ih
        norm_num [gap,fee,it,ih,this]
      simp [gap,fee,it,ih]
    rcases (show G.x 23 i = 0 ∨ G.x 23 i = -1 ∨ G.x 23 i = -2 by omega) with z|z|z
    all_goals
      change G.gap _ ≤ 113 - 16 * (4 + 2 * G.x 23 i) -
        4 * -(G.x 23 i ^ 2 + 4 * G.x 23 i) - _
      rw [z]
      norm_num
      try have := cap z
      omega

private def live : Finset I := (G.cleans.image some)ᶜ

private lemma ordinary (i : V) : some i ∈ G.live ↔ i ∉ G.cleans := by simp [live]
private lemma border_mem : none ∈ G.live := by simp [live]

private lemma offEntry (i j : I) (ne : i ≠ j) :
    G.borderedAdjacency i j = 1 ∨ G.borderedAdjacency i j = -1 := by
  cases i <;> cases j
  · contradiction
  · exact .inl rfl
  · exact .inl rfl
  rename_i i j
  rw [(G.entries i j).1,ite_eq_right (show i ≠ j by simpa using ne)]
  have := G.zero_one i j; omega

private lemma deficit_pos (i j : I) : 0 ≤ G.borderedDeficit i j := by
  cases i with
  | none =>
    cases j with
    | none => exact (by decide : (0:ℤ) ≤ 3)
    | some j => change 0 ≤ G.low j; have := G.range_low rfl j; omega
  | some i =>
    cases j with
    | none => change 0 ≤ G.low i; have := G.range_low rfl i; omega
    | some j =>
      have l := G.range_low rfl i
      rw [(G.entries i j).2]
      have := G.E_nonneg i j
      rw [show G.x (2 * ((9:ℕ):ℤ)+5) i = -G.low i by simp [low]]
      split
      · rcases l with h|h|h <;> rw [h] <;> norm_num <;> omega
      omega

private def shifted := G.borderedAdjacency - (8:ℤ) • (1 : Matrix I I ℤ)

private lemma product (i j : I) :
    (G.shifted * G.shifted.transpose) i j =
      (if i = j then 129 else 0) - 16 * G.borderedAdjacency i j - 4 * G.borderedDeficit i j := by
  let T := G.borderedAdjacency
  have b : T.transpose = T := by ext a c; exact (G.border_symm _ _).1
  unfold shifted
  change ((T - (8:ℤ) • 1) * (T - (8:ℤ) • 1).transpose) i j = _
  rw [Matrix.transpose_sub,b, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,T,
    G.gap6_bordered_equations.1]
  split <;> push_cast <;> ring

private lemma perClass (D : Finset I) (s : I → ℤ) (sg : ∀ i ∈ D, s i ^ 2 = 1)
    (i : I) (hi : i ∈ D)
    (sz : G.fee i ≠ 0 → ∃ j ∈ D, j ≠ i)
    (big : i = none → G.fee i ≠ 0 → 3 ≤ D.card) :
    let P := G.shifted * G.shifted.transpose
    G.fee i * D.card ≤ 2 * ∑ j ∈ D, (P i i - s i * s j * P i j) := by
  intro P
  have row (j) (hj : j ∈ D) :
      G.gap i - (if i = j then G.gap i else 0) ≤ P i i - s i * s j * P i j := by
    by_cases ne : i = j
    · subst j; rw [ite_eq_left rfl,← pow_two,sg i hi,one_mul,sub_self,sub_self]
    have e : s i * s j = 1 ∨ s i * s j = -1 := by
      have u : (s i * s j)^2 = 1^2 := by rw [mul_pow,sg i hi,sg j hj]; norm_num
      exact sq_eq_sq_iff_eq_or_eq_neg.mp u
    unfold P
    rw [G.product,G.product,ite_eq_right ne,ite_eq_left rfl,ite_eq_right ne]
    have := G.costCap i j ne
    have := G.deficit_pos i j
    have := G.offEntry i j ne
    rcases e with z|z <;> rw [z] <;> omega
  have z := sum_le_sum row
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi] at z
  by_cases f : G.fee i = 0
  · rw [f,zero_mul]
    rw [show G.gap i = 0 from ite_eq_left f] at z
    omega
  obtain ⟨j,hj,ne⟩ := sz f
  have d : 2 ≤ D.card := one_lt_card.mpr ⟨_,hi,_,hj,ne.symm⟩
  by_cases b : i = none
  · have := big b f
    subst i
    have g : G.gap none = 125 := by simp [gap,f]
    have w : G.fee none = 145 := by simp only [fee] at f ⊢; split_ifs at * <;> omega
    rw [g] at z; rw [w]; omega
  have g : G.gap i = G.fee i := by simp [gap,f,b]
  rw [g] at z
  have w : 0 ≤ G.fee i := by cases i <;> simp only [fee] <;> split_ifs <;> omega
  linarith only [z,mul_nonneg w (show (0:ℤ) ≤ D.card - 2 by omega)]

private lemma summed (C : Finset I) (sub : C ⊆ G.cleans.image some) (size : C.card ≤ 13) :
    ∑ i ∈ G.live, G.fee i ≤ 2 * ((G.shifted * G.shifted.transpose).trace - 258 * (C.card:ℤ)) := by
  obtain ⟨a,u,v⟩ := G.forty_nine_clean rfl
  have ha : a ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,u,v⟩
  let T := G.borderedAdjacency
  let s := fun i => T i (some a)
  have different (i : I) (hi : i ∈ G.live) (b : V) (hb : b ∈ G.cleans) : i ≠ some b :=
    fun e => (mem_compl.mp hi) (mem_image.mpr ⟨b,hb,e.symm⟩)
  have sign (i : I) (hi : i ∈ G.live) : s i ^ 2 = 1 := by
    unfold s T
    rcases G.offEntry i (some a) (different i hi a ha) with z|z <;> rw [z] <;> decide
  have entry (i : V) (hi : some i ∈ G.live) (b : V) (hb : b ∈ G.cleans) :
      T (some i) (some b) = 2*G.A b i - 1 := by
    rw [show T = G.borderedAdjacency from rfl, (G.entries i b).1,
      ite_eq_right (show i ≠ b by simpa using different _ hi b hb),add_zero,G.symm]
  have sq (i) (hi : i ∈ C) (j : I) : (T*T) i j = if i = j then 65 else 0 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (sub hi)
    have z : G.borderedDeficit (some b) j = 0 := by
      cases j with
      | none => exact neg_eq_zero.mpr (mem_filter.mp hb).2.1
      | some j => simp [(G.entries b j).2,G.clean_zero49 hb,show G.x 23 b = 0 from (mem_filter.mp hb).2.1]
    unfold T
    rw [G.gap6_bordered_equations.1,z]; norm_num
  have dg (i) (hi : i ∈ C) : T i i = 4 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (sub hi)
    simp [T,(G.border_diag b).1,show G.x 23 b = 0 from (mem_filter.mp hb).2.1]
  have ofd (i) (_ : i ∈ C) (j) (_ : j ∈ C) (ne : i ≠ j) : T i j ^ 2 = 1 := by
    unfold T; rcases G.offEntry i j ne with z|z <;> rw [z] <;> decide
  have irr : Irrational (Real.sqrt (65 : ℤ)) := irrational_size (m := 9) (by omega)
  refine projectedBound T C size irr (fun i j => (G.border_symm i j).1) sq dg ofd G.live
    (fun _ hi hc => mem_compl.mp hi (sub hc)) s G.fee sign ?_
  intro _ i hi
  let D := G.live.filter fun j => ∀ b ∈ C, s j * T j b = s i * T i b
  have mem : i ∈ D := mem_filter.mpr ⟨hi,fun _ _ => rfl⟩
  have plus (j : I) (hj : j ∈ G.live)
      (e : ∀ b ∈ G.cleans, s j * T j (some b) = s i * T i (some b)) : j ∈ D := by
    refine mem_filter.mpr ⟨hj,fun k hk => ?_⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (sub hk)
    exact e b hb
  have thin (t : V) (ht : t ∈ G.thin) (b : V) (hb : b ∈ G.cleans) :
      T (some t) (some b) = -1 := by
    have ne : t ∉ G.cleans := fun z => by
      have := (mem_filter.mp z).2.2; have := (mem_filter.mp ht).2.2; omega
    rw [entry t ((G.ordinary t).mpr ne) b hb,(G.thin_clean t ht b hb).1]; decide
  have big (n : i = none) (f : G.fee i ≠ 0) : 3 ≤ D.card := by
    have ex : G.thin ≠ ∅ := by intro e; simp [n,fee,e] at f
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr ex
    obtain ⟨j,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, G.E t j) ≠ 0 by
      change G.w t ≠ 0; rw [(mem_filter.mp ht).2.2]; decide)
    have tj : t ≠ j := by rintro rfl; simp [E] at nz
    have lt : some t ∈ G.live := (G.ordinary t).mpr fun z => by
      have := (mem_filter.mp z).2.2; have := (mem_filter.mp ht).2.2; omega
    have lj : some j ∈ G.live := (G.ordinary j).mpr fun z =>
      nz (by rw [G.E_symm,G.clean_zero49 z])
    have one (b) (hb : b ∈ G.cleans) : T (some j) (some b) = 1 := by
      rw [entry j lj b hb,(G.thin_clean t ht b hb).2 j nz]; decide
    refine two_lt_card_iff.mpr ⟨none,some t,some j,n ▸ mem,plus _ lt ?_,plus _ lj ?_,
      nofun,nofun,fun e => tj (Option.some.inj e)⟩
    · intro b hb
      unfold s; rw [n,thin t ht b hb,thin t ht a ha]; exact (by decide : (-1:ℤ)* -1 = 1*1)
    intro b hb
    unfold s; rw [n,one b hb,one a ha]; rfl
  refine G.perClass D s (fun j hj => sign j (mem_filter.mp hj).1) i mem ?_ big
  intro f
  cases i with
  | none =>
    have h := big rfl f
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
    by_cases v : x = none
    · exact ⟨y,hy,by subst x; exact ne.symm⟩
    exact ⟨x,hx,v⟩
  | some i =>
    by_cases t : i ∈ G.thin
    · refine ⟨none,plus none G.border_mem ?_,nofun⟩
      intro b hb
      unfold s; rw [thin i t b hb,thin i t a ha]; exact (by decide : (1:ℤ)*1 = -1* -1)
    have hit : i ∈ G.hits := by by_contra hn; simp [fee,t,hn] at f
    obtain ⟨k,hk,ne,opp⟩ := G.opposite hit
    have e (b) (hb : b ∈ G.cleans) : T (some k) (some b) = -T (some i) (some b) := by
      rw [entry k ((G.ordinary k).mpr hk) b hb,entry i hi b hb]; have := opp b hb; omega
    refine ⟨some k,plus _ ((G.ordinary k).mpr hk) ?_,fun h => ne (Option.some.inj h)⟩
    intro b hb
    unfold s; rw [e a ha,e b hb,neg_mul_neg]

theorem charge_bound :
    45*(G.hits.card:ℤ) + (if G.thin.card = 0 then 0 else 145) + 61*G.thin.card ≤
    2 * (129*(50-2*(min (G.cleans.card:ℤ) 13)) - 16*(194+2*G.T 23) -
      4*(3-G.Q 23-4*G.T 23)) := by
  have len : (G.cleans.image some).card = G.cleans.card :=
    card_image_of_injective G.cleans (Option.some_injective _)
  obtain ⟨C,sub,card⟩ := exists_subset_card_eq
    (show min G.cleans.card 13 ≤ (G.cleans.image some).card by omega)
  have h := G.summed C sub (by omega)
  have van (i) (hi : i ∈ G.cleans.image some) : G.fee i = 0 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have w := (mem_filter.mp hk).2.2
    have nt : k ∉ G.thin := by intro t; have := (mem_filter.mp t).2.2; omega
    have nh : k ∉ G.hits := by intro t; have := (mem_filter.mp (mem_filter.mp t).1).2.2; omega
    simp [fee,nt,nh]
  have eq : ∑ i ∈ G.live, G.fee i = ∑ i, G.fee i := by
    rw [← sum_add_sum_compl (G.cleans.image some),sum_eq_zero van,zero_add]; rfl
  rw [eq,Fintype.sum_option] at h
  have tr : (G.shifted * G.shifted.transpose).trace =
      (G.borderedAdjacency * G.borderedAdjacency).trace - 16*G.borderedAdjacency.trace + 64*50 := by
    simp only [Matrix.trace,Matrix.diag_apply,G.product,G.gap6_bordered_equations.1,
      ite_true,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_option,
      Fintype.card_fin,← mul_sum]
    push_cast; ring
  rw [tr,G.border_traces.2,G.border_traces.1,card] at h
  simp only [fee,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,Nat.cast_min] at h
  norm_num at h
  simp only [card_eq_zero]
  linarith only [h]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
