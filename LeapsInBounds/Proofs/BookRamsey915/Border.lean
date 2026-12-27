module
public import LeapsInBounds.Proofs.BookRamsey915.Profile
public import LeapsInBounds.Proofs.BookRamsey915.FiveEntries

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Border

set_option maxHeartbeats 1500000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
local notation "B" => BookGraph.borderedAdjacency (m := 9)
local notation "D" => BookGraph.borderedDeficit (m := 9)
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))
open Matrix
local notation "M" => Matrix I I ℤ

def H := D G * B G
def d (i : V) := G.low i * (4-G.low i)
def k (i : I) := D G i none
def u (i : I) := H G i none
def g (i : I) := (D G * D G) i none
def z := -G.T 23 - 6
def cubic := 27 + 9 * (-G.T 23) + 22 * (Top.doubles G).card + G.internalMass

lemma ord (i j : V) :
    D G (some i) (some j) = G.E i j + if i = j then d G i else 0 := by
  rw [(G.entries i j).2]
  unfold d low; split <;> ring

lemma kuu (i : V) : k G (some i) = G.low i := rfl
lemma k0 : k G none = 3 := rfl

lemma u0 : u G none = z G := by
  simp only [u,H,Matrix.mul_apply,Fintype.sum_option,show D G none none = 3 by rfl,
    show B G none none = -2 by rfl,Five.d1,Five.b0,mul_one,G.low_sum,z]
  norm_num; ring

lemma uOrd (i : V) :
    u G (some i) = G.w i + if G.low i = 1 then 1 else 0 := by
  simp only [u,H,Matrix.mul_apply,Fintype.sum_option,Five.d0,show B G none none = -2 by rfl,
    Five.b0,ord,mul_one,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,w,d]
  rcases G.range_low rfl i with e|e|e <;> rw [e] <;> norm_num
  ring

lemma g0 : g G none = 9+G.Q 23 := by
  simp only [g,Matrix.mul_apply,Fintype.sum_option,show D G none none = 3 by rfl,
    Five.d0,Five.d1,← sq,G.sumSq]
  norm_num

lemma gOrd (i : V) : g G (some i) = (3+d G i)*G.low i + G.loss i := by
  simp only [g,Matrix.mul_apply,Fintype.sum_option,Five.d0,show D G none none = 3 by rfl,
    ord,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,loss,mass]
  ring

lemma hOrd (i j : V) :
    H G (some i) (some j) = G.low i + d G i * (B G (some i) (some j)) +
      (5-2*G.low j)*G.E i j - G.w i + 2*G.seen i j := by
  have h (l : V) : D G (some i) (some l)*B G (some l) (some j) =
      2*(G.A j l * G.E i l) - G.E i l +
      (if l = j then (5-2*G.low j)*G.E i j else 0) +
      (if i = l then d G i * (B G (some i) (some j)) else 0) := by
    rw [ord,Five.bOrd,Five.bOrd,G.symm l j]
    split_ifs with a b c <;> subst_vars <;>
      first | ring1 | contradiction | (rw [G.symm j l]; ring1)
  simp only [H,Matrix.mul_apply,Fintype.sum_option,Five.d0,Five.b1,h,
    sum_add_distrib,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,← mul_sum,
    seen,act,w]
  ring

lemma hDiag (i : V) :
    H G (some i) (some i) = G.low i + (4-2*G.low i)*d G i + 2*G.red i - G.w i := by
  rw [hOrd,Five.bOrd,G.loopless,Five.zeroE,ite_eq_left rfl]
  unfold red; ring

lemma seenRange (i j : V) : 0 ≤ G.seen i j ∧ G.seen i j ≤ G.w i-G.E i j := by
  have a := G.endpoint j i
  rw [G.E_symm j i] at a
  exact ⟨(G.row_bound i j).1,by omega⟩

lemma square : B G * B G = (65:ℤ) • (1:M) - (4:ℤ) • D G := by
  ext i j
  simp only [G.gap6_bordered_equations.1,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply]
  split <;> norm_num

lemma ht : H G * B G = (65:ℤ) • D G - (4:ℤ) • (D G * D G) := by
  rw [H,Matrix.mul_assoc,square,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one]

lemma commute : H G * D G = D G * H G := by
  rw [H,Matrix.mul_assoc,G.gap6_bordered_equations.2]

lemma hh : H G * H G = (65:ℤ) • (D G * D G) - (4:ℤ) • (D G * D G * D G) := by
  calc
    H G * H G = D G * (H G * B G) := by
      conv_lhs => rhs; rw [H]
      rw [← Matrix.mul_assoc,commute,Matrix.mul_assoc]
    _ = _ := by
      rw [ht,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc]

lemma tu : B G *ᵥ u G = (65:ℤ) • k G - (4:ℤ) • g G := by
  funext i
  change (B G * H G) i none = _
  rw [show B G * H G = H G * B G by
      rw [H,← Matrix.mul_assoc,G.gap6_bordered_equations.2],ht]
  rfl

lemma uk : H G *ᵥ k G = D G *ᵥ u G := by
  funext i; exact congrArg (· i none) (commute G)

lemma tg : B G *ᵥ g G = D G *ᵥ u G := by
  funext i
  change (B G * (D G * D G)) i none = (D G * H G) i none
  rw [← Matrix.mul_assoc,G.gap6_bordered_equations.2,← H,commute]

lemma third : (D G * D G * D G) none none = cubic G := by
  have term (i : V) :
      (D G * D G) none (some i)*D G (some i) none =
      6*G.low i + (if G.low i = 2 then 16 else 0) + G.low i*G.loss i := by
    rw [Five.symDD,Five.d0]
    change g G (some i)*G.low i = _
    rw [gOrd]
    unfold d
    rcases G.range_low rfl i with e|e|e <;> rw [e] <;> norm_num
    ring
  rw [Matrix.mul_apply,Fintype.sum_option]
  simp only [term,show D G none none = 3 by rfl,show (D G * D G) none none = 9+G.Q 23 from g0 G,
    sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,G.low_sum,G.double_count,
    cubic,Top.doubles,internalMass]
  norm_num; ring

lemma energy : (∑ i, u G i^2) + 4*cubic G = 65*(9+G.Q 23) := by
  have w : (H G * H G) none none = ∑ i, u G i^2 := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [H,Five.symDB G none i,sq]; rfl
  rw [← w,hh,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    third,show (D G * D G) none none = 9+G.Q 23 from g0 G]
  ring

lemma norm : 4*(∑ i, g G i^2) + (∑ i, u G i*(D G *ᵥ u G) i) = 65*cubic G := by
  have a : (D G * D G * (D G * D G)) none none = ∑ i, g G i^2 := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [Five.symDD G none i,sq]; rfl
  have b : (H G * (D G * H G)) none none = ∑ i, u G i*(D G *ᵥ u G) i := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => lhs; rw [H,Five.symDB G none i]
    rfl
  have eq : H G * (D G * H G) = D G * (H G * H G) := by
    rw [← Matrix.mul_assoc,commute,Matrix.mul_assoc]
  rw [← a,← b,eq,hh,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,third,← Matrix.mul_assoc,← Matrix.mul_assoc]
  ring

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Border
