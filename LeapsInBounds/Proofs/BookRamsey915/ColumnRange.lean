module
public import LeapsInBounds.Proofs.BookRamsey915.Columns
public import LeapsInBounds.Proofs.BookRamsey915.Three

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

def kind (i : V) : Kind := ⟨G.low i,G.w i / 2⟩
def doubles : ℤ := (Top.doubles G).card

lemma twiceR (i : V) : 2*(kind G i).r = G.w i := by
  have := (G.allCaps i i).1
  unfold kind; dsimp; omega

lemma hasDouble {i : V} (h : G.low i = 2) : 1 ≤ doubles G := by
  have m : i ∈ Top.doubles G := mem_filter.mpr ⟨mem_univ _,h⟩
  have := card_pos.mpr ⟨i,m⟩
  unfold doubles; omega

lemma legal (i : V) : allowed (-G.T 23) (doubles G) (kind G i) := by
  obtain ⟨_,_,a,b,_⟩ := G.allCaps i i
  have d := twiceR G i
  have e : (kind G i).x = G.low i := rfl
  have k := G.range_low rfl i
  have v := @hasDouble G i
  unfold allowed
  refine ⟨by omega,by omega,by omega,by omega,fun t x => ?_⟩
  have := Three.lowTypes G (by omega) i (by omega)
  omega

lemma normalLoss (t : G.T 23 = -3) (i : V) (x : G.low i = 0) :
    G.loss i ≤ (kind G i).r := by
  obtain ⟨c,u,v⟩ := G.forty_nine_clean rfl
  have a := G.clean_neighbourhood c u v i
  have y : G.x (2*↑(9:ℕ)+5) i = 0 := by unfold low at x; omega
  rw [y] at a
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  have f (j : V) (_ : j ∈ univ) :
      G.E i j * G.low j + G.A c j * G.E i j ≤ G.E i j := by
    rcases H.bit j with h|h
    · rw [h,mul_zero,zero_add]
      exact mul_le_of_le_one_left (G.E_nonneg _ _) (by have := G.zero_one c j; omega)
    have z := (G.three_clean_internal H.size t c u v).1 j (by unfold low at h; omega)
    simp [h,z.1]
  have z := sum_le_sum f
  rw [sum_add_distrib] at z
  change G.loss i + _ ≤ G.w i at z
  have := twiceR G i
  norm_num at a; omega

lemma lossBounds (i : V) :
    0 ≤ G.loss i ∧ G.loss i ≤ maxB (-G.T 23) (doubles G) (kind G i) := by
  have n (j : V) : 0 ≤ G.low j := by have := G.range_low rfl j; omega
  have d := twiceR G i
  have e : (kind G i).x = G.low i := rfl
  refine ⟨sum_nonneg (s := univ) fun j _ => mul_nonneg (G.E_nonneg i j) (n j),?_⟩
  unfold maxB
  split
  next t =>
    have t' : G.T 23 = -3 := by omega
    have H : Triple G := ⟨by decide,t',G.clean_exists rfl⟩
    rcases H.bit i with h|h
    · have := normalLoss G t' i h; omega
    have := H.internal i h
    have := H.wt i
    omega
  by_cases b : doubles G > (if (kind G i).x = 2 then 1 else 0)
  · rw [ite_eq_left b]
    have z := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
      (show G.low j ≤ 2 by have := G.range_low rfl j; omega) (G.E_nonneg i j)
    rw [← sum_mul] at z
    change G.loss i ≤ G.w i*2 at z
    omega
  · rw [ite_eq_right b,twiceR]
    unfold loss mass w
    refine sum_le_sum fun j _ => ?_
    by_cases ne : i = j
    · subst j; simp [Five.zeroE]
    apply mul_le_of_le_one_right (G.E_nonneg _ _)
    have v := G.range_low rfl j
    by_contra! h
    have y : G.low j = 2 := by omega
    have := hasDouble G y
    have x : G.low i = 2 := by omega
    have sub : ({i,j} : Finset V) ⊆ Top.doubles G := by
      intro k hk; simp at hk; rcases hk with rfl|rfl <;> simp [Top.doubles,x,y]
    have w := card_le_card sub
    rw [card_pair ne] at w
    unfold doubles at b; omega

lemma cleanDegree (i j : V) (c : kind G i = ⟨0,0⟩) (a : G.A i j = 1)
    (x : (kind G j).x ≠ 0) : -G.T 23 ≠ 3 ∧ (kind G j).x < (kind G j).r := by
  have z := twiceR G i
  rw [c] at z
  have u : G.x (2*↑(9:ℕ)+5) i = 0 := by
    have y : G.low i = 0 := congrArg Kind.x c
    unfold low at y; omega
  have w : G.w i = 0 := z.symm
  have l := G.clean_neighbourhood i u w j
  rw [a] at l
  have n : 0 ≤ ∑ k, G.A i k * G.E j k := (G.row_bound j i).1
  have r := twiceR G j
  change G.low j ≠ 0 at x
  constructor
  · intro t
    have q : G.T 23 = -3 := by omega
    have H : Triple G := ⟨by decide,q,G.clean_exists rfl⟩
    have h := H.bit j
    have := (G.three_clean_internal H.size q i u w).1 j (by unfold low at *; omega)
    omega
  change G.low j < _
  have y : G.x (2*↑(9:ℕ)+5) j = -G.low j := by simp [low]
  rw [y] at l
  rcases G.range_low rfl j with k|k|k <;> rw [k] at l ⊢ <;> norm_num at l <;> omega

lemma fullLow (t : G.T 23 = -3) (i j : V) (ne : i ≠ j) (x : G.low i = 1)
    (y : G.low j = 1) (q : G.q i = 2) : G.A i j = 1 := by
  have H : Triple G := ⟨by decide,t,G.clean_exists rfl⟩
  have b := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := univ)
    (f := fun k => G.low k - G.A i k*G.low k) (subset_univ _)
    (fun k _ _ => sub_nonneg.mpr (mul_le_of_le_one_left (H.nn k)
      (by have := G.zero_one i k; omega)))
  rw [sum_pair ne,x,y,G.loopless,sum_sub_distrib,H.total] at b
  change _ ≤ 3-G.q i at b
  have := G.zero_one i j; omega

lemma admissiblePair (i j : V) (ne : i ≠ j) :
    admissible (-G.T 23) (kind G i) (kind G j) (G.A i j) (G.E i j) := by
  refine ⟨fun a c => cleanDegree G i j c a,fun a c => cleanDegree G j i c ((G.symm j i).trans a),
    ?_,?_,?_⟩
  · intro l r
    have thin (k : V) (e : kind G k = ⟨1,1⟩) : k ∈ G.thin := by
      have z := twiceR G k
      rw [e] at z
      have x : G.low k = 1 := congrArg Kind.x e
      simp only [thin,mem_filter,mem_univ,true_and]
      unfold low at x; norm_num at z; omega
    obtain ⟨c,x,z⟩ := G.forty_nine_clean rfl
    have hc : c ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,x,z⟩
    by_contra e
    have := (G.thin_clean i (thin i l) c hc).2 j e
    have := (G.thin_clean j (thin j r) c hc).1
    omega
  · intro t l r
    have x : G.low i = 1 := congrArg Kind.x l
    have y : G.low j = 1 := congrArg Kind.x r
    have d := twiceR G i
    rw [l] at d
    have := G.row i
    norm_num [x] at d this
    exact fullLow G (by omega) i j ne x y (by omega)
  intro t x y
  have H : Triple G := ⟨by decide,show G.T 23 = -3 by omega,G.clean_exists rfl⟩
  have h := H.part i j x
  have g := H.part j i y
  rw [G.E_symm j i] at g
  have l := H.internal i x
  have r := H.internal j y
  have s := H.wt i
  have u := H.wt j
  change G.low i = 1 at x
  change G.low j = 1 at y
  have := twiceR G i
  have := twiceR G j
  omega

lemma validLine (i j : V) (ne : i ≠ j) :
    line (kind G i) (kind G j) (G.A i j) (G.E i j) (H G (some i) (some j)) := by
  have r := seenRange G i j
  have e : H G (some i) (some j) =
      base (kind G i) (kind G j) (G.A i j) (G.E i j) + 2*G.seen i j := by
    rw [hOrd,Five.bOrd,ite_eq_right ne,add_zero,base,twiceR]
    rfl
  unfold line
  rw [e,twiceR]; omega

lemma capPair (i j : V) : G.E i j ≤ cap (kind G i) := by
  have a := G.allCaps i j
  have h := twiceR G i
  unfold cap
  change _ ≤ min _ ((kind G i).r + if G.low i = 0 then 0 else if G.low i = 1 then 2 else 3)
  split_ifs <;> omega

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
