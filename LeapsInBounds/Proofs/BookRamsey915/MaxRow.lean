module
public import LeapsInBounds.Proofs.BookRamsey915.Histogram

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

lemma binary (b : doubles G = 0) (i : V) : G.low i = 0 ∨ G.low i = 1 := by
  have v := G.range_low rfl i
  have d := @hasDouble G i
  omega

lemma sumU (b : doubles G = 0) : ∑ i, u G (some i) = 147+2*G.T 23 := by
  have e (i) : u G (some i) = G.w i + G.low i := by
    rw [uOrd]
    rcases binary G b i with x|x <;> simp [x]
  have w : (∑ i, G.w i) = 3*(49-G.Q 23) := G.total_mass
  have q : G.Q 23 = -G.T 23 + 2*doubles G := G.double_count
  simp only [e,sum_add_distrib,G.low_sum]
  norm_num; omega

lemma neighborSum (b : doubles G = 0) (i : V) (x : G.low i = 1) :
    (∑ j, G.A i j*(kind G j).r)+G.loss i = 49+G.T 23-2*(kind G i).r := by
  have h := TuRow G i
  rw [sum_erase_eq_sub (mem_univ i),G.loopless,gOrd,d,x,z] at h
  have z (j : V) : (2*G.A i j-1)*u G (some j) =
      4*(G.A i j*(kind G j).r)+2*(G.A i j*G.low j)-u G (some j) := by
    have d := twiceR G j
    rw [uOrd,← d]
    rcases binary G b j with y|y <;> rw [y] <;> norm_num <;> ring
  have q : (∑ j, G.A i j*G.low j) = G.q i := rfl
  simp only [z,sum_sub_distrib,sum_add_distrib,← mul_sum,sumU G b,q] at h
  simp only [uOrd,x,ite_true] at h
  have a := G.row i
  rw [x] at a
  change G.w i = 3+G.T 23+3*1-1^2+2*G.q i at a
  linarith only [h,a,twiceR G i]

def shortage (k : ℤ) (i : Kind) :=
  if i.x = 1 then max 0 (k-i.r) else if i.r = 0 then 1 else 0

lemma neighborMin (b : doubles G = 0) (i : V) (k : ℤ) :
    23-G.low i+(k-1)*G.q i-(∑ j, shortage k (kind G j)) ≤ ∑ j, G.A i j*(kind G j).r := by
  have l (j : V) (_ : j ∈ univ) :
      G.A i j + (k-1)*(G.A i j*G.low j) - shortage k (kind G j) ≤
        G.A i j*(kind G j).r := by
    have a := legal G j
    unfold allowed at a
    rw [vx] at a
    rw [shortage,vx]
    rcases binary G b j with x|x <;> rcases G.zero_one i j with y|y <;>
      rw [x,y] <;> norm_num <;> omega
  have m := sum_le_sum l
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,show (∑ j, G.A i j) = 23-G.low i
    from G.degree i] at m
  exact m

theorem maxRow {P : Histogram} (h : Represents G P) (b : doubles G = 0)
    (r k : ℤ) (p : 0 < population G ⟨1,r⟩) :
    22+(k-1)*((-G.T 23-3)/2+r-1)-total P (shortage k) +
      max 0 (2*r-(total P massSquare-G.internalMass)) ≤ 49+G.T 23-2*r := by
  unfold population at p
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun j => kind G j = ⟨1,r⟩).card by omega)
  have e := (mem_filter.mp hi).2
  have x : G.low i = 1 := congrArg Kind.x e
  have y : (kind G i).r = r := congrArg Kind.r e
  have a := neighborMin G b i k
  have f := neighborSum G b i x
  rw [qRow,x,y,ite_eq_right (by decide : (1:ℤ) ≠ 0)] at a
  have d := crossCap G i x
  have n := (lossBounds G i).1
  unfold cross at d
  rw [h,h]
  simp only [massSquare,vx,twiceR]
  rw [y] at f
  have v := twiceR G i
  rw [y] at v
  omega

lemma availableDegree (c : V) (hc : c ∈ G.cleans) (j : V) :
    G.A c j * G.low j ≤ if (kind G j).r ≤ G.low j then 0 else G.low j := by
  have k : kind G c = ⟨0,0⟩ := by
    obtain ⟨x,w⟩ := (mem_filter.mp hc).2
    change G.x 23 c = 0 at x
    simp [kind,low,w,x]
  rcases G.zero_one c j with a|a
  · rw [a,zero_mul]; have := G.range_low rfl j; split <;> omega
  rw [a,one_mul]
  by_cases v : G.low j = 0
  · simp [v]
  have := (cleanDegree G c j k a v).2
  rw [vx] at this
  rw [ite_eq_right (not_le_of_gt this)]

theorem clean_degree {P : Histogram} (h : Represents G P) :
    (-G.T 23-3)/2 ≤ total P (fun i => if i.r ≤ i.x then 0 else i.x) := by
  obtain ⟨c,x,z⟩ := G.forty_nine_clean rfl
  have m : c ∈ G.cleans := mem_filter.mpr ⟨mem_univ _,x,z⟩
  have q : G.q c = (-G.T 23-3)/2 := by
    change G.x 23 c = 0 at x
    rw [qRow]; simp [kind,z,low,x]
  rw [h,← q]
  exact sum_le_sum fun j _ => availableDegree G c m j

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
