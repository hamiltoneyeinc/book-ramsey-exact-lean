module
public import LeapsInBounds.Proofs.BookRamsey915.Border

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

def triangle (i : V) := ∑ j, ∑ l, G.E i j * G.E i l * G.E j l

lemma triangular (i : V) :
    0 ≤ triangle G i ∧ triangle G i ≤ ∑ j, G.E i j ^ 2 * (G.w j - G.E i j) := by
  refine ⟨sum_nonneg fun j _ => sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (G.E_nonneg _ _) (G.E_nonneg _ _)) (G.E_nonneg _ _),?_⟩
  let f (j l) := G.E i j^2*(G.E j l - if l = i then G.E i j else 0)
  have e (j l) : 2*(G.E i j * G.E i l * G.E j l) ≤ f j l + f l j := by
    unfold f
    by_cases h : j = i
    · subst j; simp [Five.zeroE,G.E_symm l i]
    by_cases a : l = i
    · subst l; simp [Five.zeroE,G.E_symm j i]
    simp only [h,a,ite_false,sub_zero,G.E_symm l j]
    nlinarith only [mul_nonneg (sq_nonneg (G.E i j-G.E i l)) (G.E_nonneg j l)]
  have sum (j) : ∑ l, f j l = G.E i j^2*(G.w j-G.E i j) := by
    simp only [f,← mul_sum,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,w]
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun l _ => e j l
  simp only [← mul_sum,sum_add_distrib] at h
  rw [sum_comm (f := fun j l => f l j)] at h
  simp only [sum] at h
  unfold triangle
  linarith only [h]

lemma ddOrd (i j : V) :
    (D G * D G) (some i) (some j) = G.low i*G.low j +
      (∑ l, G.E i l * G.E j l) + d G i * D G (some i) (some j) +
      d G j * G.E i j := by
  have h (l : V) : D G (some i) (some l)*D G (some l) (some j) =
      G.E i l * G.E j l +
      (if i = l then d G i * D G (some i) (some j) else 0) +
      (if l = j then d G j * G.E i j else 0) := by
    rw [ord,ord,ord,G.E_symm l j]
    split_ifs with a b c <;> subst_vars <;>
      first | ring1 | contradiction | (rw [G.E_symm j l]; ring1)
  simp only [Matrix.mul_apply,Fintype.sum_option,Five.d0,Five.d1,h,sum_add_distrib,
    sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
  ring

lemma ddDiag (i : V) :
    (D G * D G) (some i) (some i) = d G i ^ 2 + G.low i^2 + ∑ j, G.E i j^2 := by
  rw [ddOrd,ord,Five.zeroE,ite_eq_left rfl]
  simp only [sq]; ring

lemma contractRow (L : M) (i : V) :
    (L * D G) (some i) (some i) =
      L (some i) none * G.low i + L (some i) (some i)*d G i +
      ∑ j, G.E i j*L (some i) (some j) := by
  have e (j) : L (some i) (some j) * D G (some j) (some i) =
      G.E i j * L (some i) (some j) +
      (if j = i then L (some i) (some i)*d G i else 0) := by
    rw [ord,G.E_symm j i]
    split <;> subst_vars <;> ring
  simp only [Matrix.mul_apply,Fintype.sum_option,e,Five.d1,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  ring

lemma cubeDiag (i : V) :
    (D G * D G * D G) (some i) (some i) =
      d G i^3 + (3+2*d G i)*G.low i^2 + 2*G.low i*G.loss i +
      (∑ j, (2*d G i+d G j)*G.E i j^2) + triangle G i := by
  rw [contractRow,ddDiag,show (D G * D G) (some i) none = (3+d G i)*G.low i+G.loss i
    from gOrd G i]
  have e (j) : G.E i j * (D G * D G) (some i) (some j) =
      G.low i*(G.E i j*G.low j) + (∑ l, G.E i j * G.E i l * G.E j l) +
      d G i*G.E i j^2 + d G j*G.E i j^2 := by
    rw [ddOrd,ord]
    simp only [mul_assoc (G.E i j) (G.E i _),← mul_sum]
    split
    · subst j; rw [Five.zeroE]; ring
    ring
  simp only [e,sum_add_distrib,← mul_sum,add_mul (2*d G i),loss,mass,triangle]
  ring

lemma uSquare (i : I) :
    (∑ j, H G i j ^ 2) = 65*(D G * D G) i i - 4*(D G * D G * D G) i i := by
  have e : (H G * H G) i i = ∑ j, H G i j^2 := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [H,Five.symDB G j i,sq]
  rw [← e,hh]; rfl

lemma highBorder :
    (B G * (D G*D G*D G)) none none = (∑ i, u G i*g G i) ∧
    (D G*D G*D G*D G) none none = ∑ i, g G i^2 := by
  constructor
  · rw [Matrix.mul_assoc (D G) (D G) (D G),← Matrix.mul_assoc,G.gap6_bordered_equations.2,
      Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [Five.symDB G none i]; rfl
  rw [Matrix.mul_assoc (D G*D G),Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by rw [Five.symDD G none i,sq]; rfl

lemma rowT (i : V) : (∑ j, B G (some i) j) = 3-4*G.low i := by
  simp only [Fintype.sum_option,Five.b0,Five.bOrd,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    show (∑ j, G.A i j) = G.deg i by rfl,G.degree]
  push_cast; ring

lemma rowH (i : V) :
    (∑ j, H G (some i) j) = 47*G.low i + (3-4*G.low i)*d G i +
      3*G.w i - 4*G.loss i := by
  have base : ∑ j, B G none j = 47 := by
    simp [Fintype.sum_option,Five.b1,show B G none none = -2 by rfl]
  unfold H
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [Fintype.sum_option,base,Five.d0]
  have e (j) : D G (some i) (some j) * (∑ k, B G (some j) k) =
      3*G.E i j - 4*(G.E i j*G.low j) +
      (if i = j then (3-4*G.low i)*d G i else 0) := by
    rw [rowT,ord]
    split <;> subst_vars <;> ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,
    w,loss,mass]
  ring

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Border
