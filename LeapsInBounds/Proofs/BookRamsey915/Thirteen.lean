module
public import LeapsInBounds.Proofs.BookRamsey915.Charge
public import LeapsInBounds.Proofs.BookRamsey915.ThirteenCases

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Thirteen

private def penalty (i : V) := if G.low i = 0 ∧ 2 < G.w i then G.w i + 2 else 0
private def fixedPart (i : V) := 4 + 34*G.low i + 2*G.low i^2 -
  (if i ∈ G.cleans then 4 else 0) - (if i ∈ G.thin then 24 else 0)

private lemma charge_count (loss : G.T 23 = -13) (b : ℤ) (q : G.Q 23 = 13+2*b) :
    2*(36+b-G.cleans.card-G.hits.card : ℤ) ≤ ∑ i, G.crossing i + ∑ i, G.penalty i := by
  let f (i j : V) := if j ∈ G.units then G.E i j else 0
  have eq : ∑ i, ∑ j, f i j = 2*(G.units.card:ℤ) := by
    rw [sum_comm]
    have t (j) (_ : j ∈ univ) : ∑ i, f i j = if j ∈ G.units then 2 else 0 := by
      by_cases h : j ∈ G.units
      · simp only [f,h,ite_true,fun i => G.E_symm i j]
        exact (mem_filter.mp h).2.2
      simp [f,h]
    rw [sum_congr rfl t,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  have step (i : V) (_ : i ∈ univ) :
      2-3*G.low i+G.low i^2 - (if i ∈ G.cleans then 2 else 0) + (∑ j, f i j) ≤
      (if i ∈ G.hits then 2 else 0) + (if i ∈ G.units then 2 else 0) +
      G.crossing i + G.penalty i := by
    have ub : ∑ j, f i j ≤ G.w i := sum_le_sum (s := univ) fun j _ => by
      unfold f; split; exact le_rfl; exact G.E_nonneg i j
    have hv : 0 ≤ (if i ∈ G.hits then (2:ℤ) else 0) := by split <;> decide
    have nonneg := G.crossing_nn i
    by_cases x : G.low i = 0
    · have un : i ∈ G.units ↔ G.w i = 2 := by
        change -G.x 23 i = 0 at x
        simp [units,show G.x 23 i = 0 by omega]
      by_cases it : i ∈ G.units
      · have wi := un.mp it
        have d : ∑ j, f i j ≤ if i ∈ G.hits then (2:ℤ) else 0 := by
          split
          · omega
          rename_i nh
          apply sum_nonpos
          intro j _
          unfold f
          split
          · rename_i hj
            have z : G.E j i = 0 := by
              by_contra v; exact nh (mem_filter.mpr ⟨it,j,hj,v⟩)
            rw [G.E_symm,z]
          exact le_rfl
        simp only [x,penalty,wi,it,ite_true]
        split_ifs at * <;> omega
      have := G.levels rfl i
      have nw : G.w i ≠ 2 := mt un.mpr it
      simp only [penalty,x,ite_eq_right it]
      by_cases c : i ∈ G.cleans
      · have := (mem_filter.mp c).2.2
        rw [ite_eq_left c,ite_eq_right (show ¬(True ∧ 2 < G.w i) from fun e => by omega)]
        omega
      have gt : 2 < G.w i := by
        rcases this with e|e|e|e
        · exact (c e.2.1).elim
        all_goals omega
      rw [ite_eq_right c,ite_eq_left (show True ∧ 2 < G.w i from ⟨trivial,gt⟩)]
      omega
    have d : ∑ j, f i j ≤ G.crossing i := by
      rw [crossing,ite_eq_right x]
      apply sum_le_sum
      intro j _
      unfold f
      split
      · rename_i hj
        have h : G.low j = 0 := by
          unfold low; rw [show G.x (2*((9:ℕ):ℤ)+5) j = 0 from (mem_filter.mp hj).2.1]; rfl
        rw [ite_eq_left h]
      split; exact G.E_nonneg i j; exact le_rfl
    have l := G.range_low rfl i
    rcases (show G.low i = 1 ∨ G.low i = 2 by omega) with z|z <;>
      simp only [penalty,z] <;> split_ifs at * <;> omega
  have z := sum_le_sum step
  have tot : ∑ i, G.low i = -G.T 23 := G.low_sum
  have sq : ∑ i, G.low i^2 = G.Q 23 := by simp [low,Q]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,eq,tot,sq,loss,q,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin] at z
  push_cast at z
  linarith only [z]

private lemma maxrow (loss : G.T 23 = -13) (q : G.Q 23 = 13)
    (i : V) (x : G.low i = 1) (r : ℤ) (w : G.w i = 2*r) :
    8 + 2*r - G.thin.card + max 0 (2*r - ∑ j, G.crossing j) ≤ 36 - 2*r := by
  have bits (j : V) : G.low j = 0 ∨ G.low j = 1 := by
    have l (k) : G.low k ≤ G.low k^2 := by
      rcases G.range_low rfl k with v|v|v <;> rw [v] <;> decide
    have e : ∑ k, G.low k^2 ≤ ∑ k, G.low k := by
      rw [G.low_sum,show (∑ k, G.low k^2) = G.Q 23 by simp [low,Q]]
      change G.Q 23 ≤ -G.T 23; omega
    have := sat (f := G.low) (g := fun k => G.low k^2) l e j
    rcases G.range_low rfl j with t|t|t
    · exact .inl t
    · exact .inr t
    norm_num [t] at this
  have ux : G.U 23 i = G.q i := by
    unfold BookGraph.q act U
    exact sum_congr rfl fun j _ => by
      have t : G.x 23 j = -G.low j := by simp [low]
      rcases bits j with e|e <;> rw [t,e] <;> ring
  have aw := G.two_Aw_identity 23 i
  obtain ⟨hb,ha,hh,hc,hl⟩ := G.constants
  have rel := G.loss_eq i
  have row := G.row i
  have xi : G.x 23 i = -1 := by unfold low at x; exact neg_eq_iff_eq_neg.mp x
  norm_num at hb ha hh hc hl rel row aw
  rw [hb,ha,hh,hc,hl,xi,ux,loss,q,w] at aw
  rw [x,w,loss] at row
  have lower (j : V) (_ : j ∈ univ) : 4*(G.A i j * G.low j) -
      (if j ∈ G.thin then 2 else 0) ≤ G.A i j * G.w j := by
    have hw := G.levels rfl j
    have := bits j
    have th : j ∈ G.thin ↔ G.low j = 1 ∧ G.w j = 2 := by
      simp only [thin,low,mem_filter,mem_univ,true_and]; omega
    by_cases v : j ∈ G.thin
    · obtain ⟨a,d⟩ := th.mp v
      rw [ite_eq_left v,a,d]
      have := G.zero_one i j; omega
    have h : 4*G.low j ≤ G.w j := by
      have nv := mt th.mpr v
      omega
    rw [ite_eq_right v,sub_zero,← mul_assoc,mul_comm (4:ℤ),mul_assoc]
    exact mul_le_mul_of_nonneg_left h (G.an _ _)
  have lb := sum_le_sum lower
  simp only [sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at lb
  change 4*G.q i - _ ≤ _ at lb
  have z : G.w i = G.crossing i + G.loss i := by
    rw [crossing,ite_eq_right (by omega),BookGraph.loss,mass,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases bits j with h|h <;> simp [h]
  have c := single_le_sum (s := univ) (f := G.crossing)
    (fun j _ => G.crossing_nn j) (mem_univ i)
  have g : 0 ≤ G.loss i := sum_nonneg (s := univ) (f := fun j => G.E i j * G.low j)
    fun j _ => mul_nonneg (G.E_nonneg i j) (by have := bits j; omega)
  rw [max_def]
  split <;> linarith only [aw,lb,row,rel,w,c,g,z]

private lemma normal_rate (w z t : ℤ) (lo : 4 ≤ w) (hi : w ≤ 16) (e : w-2 ≤ 2*z)
    (ht : (if z ≤ 4 then 63 else 81) ≤ t) :
    7*(w^2-4+4*(w+2)) ≤ 2*t*(w-2) := by
  split at ht
  · have := mul_le_mul_of_nonneg_right ht (show 0 ≤ w-2 by omega)
    nlinarith only [this,mul_nonneg (show 0 ≤ w-4 by omega) (show 0 ≤ 10-w by omega)]
  have := mul_le_mul_of_nonneg_right ht (show 0 ≤ w-2 by omega)
  nlinarith only [this,mul_nonneg (show 0 ≤ w-4 by omega) (show 0 ≤ 16-w by omega),lo,hi]

private lemma extra_rate (b m z : ℤ) (i : V)
    (bound : G.extra i ≤ 2*z)
    (mx : G.low i = 1 → G.extra i ≤ 2*m)
    (nd : G.low i = 2 → b ≠ 0) :
    G.rowEnergy i - G.fixedPart i ≤ 2*slope b m z * G.extra i ∧
    7*(G.rowEnergy i - G.fixedPart i + 4*G.penalty i) ≤ 2*rate b m z * G.extra i := by
  have th : i ∈ G.thin ↔ G.low i = 1 ∧ G.w i = 2 := by
    simp only [thin,low,mem_filter,mem_univ,true_and]; omega
  have nine : 9 ≤ slope b m z := by unfold Thirteen.slope; split <;> omega
  have rate' : 7*slope b m z ≤ rate b m z := le_max_left _ _
  have basic := G.wmax49 i
  have ev := (G.gap6_odd_deficit_parity (by decide) i).1
  unfold rowEnergy fixedPart penalty
  rcases G.levels rfl i with ⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩|⟨x,c,w,e⟩
  · norm_num [x,c,w,e,th]
  · have le : 0 ≤ G.w i - 2 := by omega
    rw [e] at bound
    rw [e]
    by_cases small : G.w i = 2
    · norm_num [x,c,small,th]
    have gt : 2 < G.w i := by omega
    norm_num [x,c,th,gt]
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right nine le,
      mul_nonneg le (show 0 ≤ 16-G.w i by omega)],
      normal_rate _ z _ (by omega) basic bound (le_max_right _ _)⟩
  · norm_num [x,c,w,e,th]
  have lt : 0 ≤ G.w i - 4 := by omega
  have nt : i ∉ G.thin := by rw [th]; omega
  rw [e] at bound ⊢
  have rr := mul_le_mul_of_nonneg_right rate' lt
  rcases x with x|x
  · have sl : G.w i + 10 ≤ 2*slope b m z := by
      have := mx x
      unfold Thirteen.slope; split <;> omega
    norm_num [x,c,nt]
    constructor <;> nlinarith only [rr,mul_le_mul_of_nonneg_right sl lt]
  have sl : G.w i + 20 ≤ 2*slope b m z := by
    have d := G.missed_weight rfl i i
    have p := G.row i
    have h := G.odd_loss_bound rfl
    rw [G.loopless,x] at d
    rw [x] at p
    norm_num at d p h
    simp [Thirteen.slope,nd x]
    omega
  norm_num [x,c,nt]
  constructor <;> nlinarith only [rr,mul_le_mul_of_nonneg_right sl lt]

private lemma noDouble (loss : G.T 23 = -13) (b : ℤ) (q : G.Q 23 = 13+2*b)
    (i : V) (x : G.low i = 2) : b ≠ 0 := by
  have h := single_le_sum (s := univ) (f := fun j => G.low j^2 - G.low j)
    (fun j _ => by rcases G.range_low rfl j with e|e|e <;> rw [e] <;> decide) (mem_univ i)
  rw [sum_sub_distrib,G.low_sum,show (∑ j, G.low j^2) = G.Q 23 by simp [low,Q],x] at h
  norm_num at h
  omega

private lemma peak (b : ℤ) (loss : G.T 23 = -13) (q : G.Q 23 = 13+2*b) :
    ∃ i : V, ∃ m : ℤ, 0 ≤ m ∧ m ≤ 6 ∧ G.extra i = 2*m ∧
      (∀ j, G.low j = 1 → G.extra j ≤ 2*m) ∧
      G.rowEnergy i - G.fixedPart i = 4*m*(m+7) ∧ G.penalty i = 0 ∧
      (b = 0 → m > 0 → 8 + 2*(m+2) - G.thin.card +
        max 0 (2*(m+2) - ∑ j, G.crossing j) ≤ 36 - 2*(m+2)) := by
  obtain ⟨i,_,top⟩ := exists_max_image univ
    (fun j => if G.low j = 1 then G.extra j else 0) univ_nonempty
  have mx (j) (hj : G.low j = 1) := top j (mem_univ j)
  by_cases e : G.low i = 1 ∧ 4 ≤ G.w i
  · obtain ⟨x,w⟩ := e
    have nc : i ∉ G.cleans := fun h => by have := (mem_filter.mp h).2.2; omega
    have nt : i ∉ G.thin := fun h => by have := (mem_filter.mp h).2.2; omega
    have ev := (G.gap6_odd_deficit_parity (by decide) i).1
    have ub := G.wmax49 i
    let m := (G.w i-4)/2
    have wi : G.w i = 2*(m+2) := by unfold m; omega
    have ex : G.extra i = 2*m := by unfold extra; rw [x,ite_eq_right nc,ite_eq_right nt]; omega
    refine ⟨i,m,by omega,by omega,ex,fun j y => ?_,?_,?_,fun a _ => ?_⟩
    · simpa only [y,x,ite_true,ex] using mx j y
    · simp [rowEnergy,fixedPart,x,wi,nc,nt]; ring
    · simp [penalty,x]
    exact G.maxrow loss (by omega) i x _ wi
  obtain ⟨k,x,w⟩ := G.forty_nine_clean rfl
  have kc : k ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,x,w⟩
  have kt : k ∉ G.thin := fun h => by have := (mem_filter.mp h).2.2; omega
  have kz : G.low k = 0 := by unfold low; rw [x]; decide
  refine ⟨k,0,le_rfl,by decide,?_,fun j y => ?_,?_,?_,by omega⟩
  · simp [extra,kz,w,kc,kt]
  · have t := mx j y
    rw [ite_eq_left y] at t
    have := G.levels rfl i
    split at t <;> omega
  · simp [rowEnergy,fixedPart,kz,w,kc,kt]
  simp [penalty,w]

/-- Concentrate the surplus at one low vertex. Apply the linear bounds
for all other rows, once with the charge for lost unit vertices and
once without it. -/
theorem exclude_thirteen (loss : G.T 23 = -13) : False := by
  let c : ℤ := G.cleans.card
  let u : ℤ := G.thin.card
  let b := ∑ i, if G.low i = 2 then (1:ℤ) else 0
  have blo : 0 ≤ b := sum_nonneg fun _ _ => by split <;> decide
  have sq : ∑ i, G.low i^2 = G.Q 23 := by simp [low,Q]
  have tot : ∑ i, G.low i = 13 := by rw [G.low_sum]; exact neg_eq_iff_eq_neg.mpr loss
  have q : G.Q 23 = 13+2*b := by
    rw [← sq,← tot]
    unfold b
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases G.range_low rfl i with x|x|x <;> norm_num [x]
  have ul : u ≤ 13 := by
    have pt (i : V) (_ : i ∈ univ) : (if i ∈ G.thin then (1:ℤ) else 0) ≤ G.low i := by
      split
      · rename_i h; unfold low; rw [(mem_filter.mp h).2.1]; decide
      have := G.range_low rfl i; omega
    have v := sum_le_sum pt
    rw [tot,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at v
    exact v
  have pos : 1 ≤ c := by
    obtain ⟨i,x,w⟩ := G.forty_nine_clean rfl
    have : 0 < G.cleans.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,x,w⟩⟩
    unfold c; omega
  have cap : c ≤ 15 ∧ 3*b ≤ c := by
    have l := G.clean_loss_bounds rfl
    change 3 ≤ -G.T 23 ∧ _ ∧ 3*G.Q 23 + -G.T 23 ≤ 49+3+2*c ∧
      ((9 = 7 ∧ _) ∨ (9 = 9 ∧ G.cleans.card ≤ 15 ∧ _)) at l
    unfold c at *
    omega
  have prod : c*(u+2) ≤ 65 := by
    have h : G.cleans.card*(G.thin.card+2) ≤ 65 := G.clean_thin_bound rfl
    unfold c u; exact_mod_cast h
  have last : c = 15 → 3 ≤ b := by
    intro t
    obtain ⟨_,hi,block⟩ := G.rank_limits rfl
    obtain ⟨a,ev,sz,rk,cs⟩ := block 15 (by unfold c at t; omega)
    rw [Nat.even_iff] at ev
    norm_num at hi rk cs
    by_contra! h
    have al : 4 ≤ a := by omega
    nlinarith
  obtain ⟨k,m,lo,hi,ex,mx,val,p0,row⟩ := G.peak b loss q
  let z := c+u-8-2*b-m
  have ge (i) : 0 ≤ G.extra i := by have := G.levels rfl i; omega
  have totE : ∑ i, G.extra i = 2*z + 2*m := by
    rw [G.extra_sum]
    unfold z c u
    norm_num; omega
  have rest : ∑ i ∈ univ.erase k, G.extra i = 2*z := by
    have := add_sum_erase univ G.extra (mem_univ k); omega
  have nz : 0 ≤ z := by
    have h := sum_nonneg (s := univ.erase k) fun i _ => ge i; omega
  have rates (i) (v : i ∈ univ.erase k) :=
    G.extra_rate b m z i ((single_le_sum (f := G.extra) (fun j _ => ge j) v).trans rest.le)
      (mx i) (G.noDouble loss b q i)
  have simple := sum_le_sum (s := univ.erase k) fun i v => (rates i v).1
  have strong := sum_le_sum (s := univ.erase k) fun i v => (rates i v).2
  rw [← mul_sum,rest] at simple
  rw [← mul_sum,← mul_sum,rest] at strong
  have p := G.energy_lower rfl
  norm_num at p
  rw [loss,q] at p
  have baseline : ∑ i, G.fixedPart i = 664+4*b-4*c-24*u := by
    simp only [fixedPart,sum_sub_distrib,sum_add_distrib,← mul_sum,tot,sq,q,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fin]
    unfold c u; push_cast; ring
  have sum : ∑ i ∈ univ.erase k, (G.rowEnergy i - G.fixedPart i) =
      (∑ i, G.rowEnergy i) - (664+4*b-4*c-24*u) - 4*m*(m+7) := by
    rw [← baseline, ← sum_sub_distrib, ← val]
    exact (eq_sub_iff_add_eq.mpr (sum_erase_add _ _ (mem_univ _)))
  rw [sum] at simple
  have zero := sum_erase_add univ G.penalty (mem_univ k)
  rw [p0,add_zero] at zero
  rw [sum_add_distrib, sum,← mul_sum, zero] at strong
  refine Thirteen.impossible c b u m z G.hits.card (∑ i, G.crossing i)
    ⟨pos,cap.1⟩ ⟨blo,cap.2⟩ ⟨by unfold u; omega,ul⟩ prod ⟨lo,hi⟩ nz rfl last
    (sum_nonneg fun i _ => G.crossing_nn i) ?_ row ?_ ?_
  · unfold Thirteen.base
    linarith only [simple,p]
  · have a := G.charge_count loss b q
    unfold Thirteen.base
    change 2*(36+b-c-G.hits.card : ℤ) ≤ _ at a
    linarith only [strong,p,a]
  have ch := G.charge_bound
  rw [loss,q] at ch
  unfold c u
  simp only [Int.natCast_eq_zero]
  norm_num at ch ⊢
  linarith only [ch]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
