module
public import LeapsInBounds.Proofs.BookRamsey915.RowSums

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


def score (p : Moments) (i : I) : ℤ :=
  p.a + p.b*T G i i + p.c*D G i i + p.d*H G i i + p.e*(D G*D G) i i
    + p.f*(H G*D G) i i + p.g*(H G*H G) i i +
    p.h*(T G*(D G*D G*D G)) i i + p.i*(D G*D G*D G*D G) i i

lemma hhProd : T G^2*D G^2 = H G*H G := by
  have td : T G * D G = H G := G.gap6_bordered_equations.2
  calc
    _ = T G * (T G * D G) * D G := by rw [sq,sq,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    _ = H G * H G := by
      rw [td,show T G * H G = H G * T G by
        rw [H,← Matrix.mul_assoc,G.gap6_bordered_equations.2],Matrix.mul_assoc,td]

lemma score_eq (p : Moments) (i : I) :
    (∑ j, Top.mass G i j * value p ((Top.joint G).t j) ((Top.joint G).k j)) =
      (score G p i:ℝ) := by
  have m (a b : ℕ) :
      ∑ j, Top.mass G i j * ((Top.joint G).t j^a * (Top.joint G).k j^b) =
        ((T G^a * D G^b) i i:ℝ) := by
    rw [Top.moments]
    have pow (A : Matrix I I ℤ) (n : ℕ) :
        (A.map (Int.castRingHom ℝ))^n = (A^n).map (Int.castRingHom ℝ) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,pow_succ,ih,Matrix.map_mul]
    rw [Top.adj,Top.defic,pow,pow,← Matrix.map_mul]; rfl
  have a := m 1 0
  have b := m 0 1
  have c := m 1 1
  have d := m 0 2
  have e := m 1 2
  have f := m 2 2
  have g := m 1 3
  have h := m 0 4
  rw [hhProd] at f
  simp only [pow_zero,pow_one,one_mul,mul_one] at a b c d e g h
  have td : T G * D G = H G := G.gap6_bordered_equations.2
  rw [td] at c
  rw [sq (D G)] at d
  rw [sq (D G),← Matrix.mul_assoc,td] at e
  rw [pow_succ,sq (D G)] at g
  rw [pow_succ,pow_succ (D G) 2,sq (D G)] at h
  have pull (a : ℤ) (y : I → ℝ) :
      (∑ j, Top.mass G i j * ((a:ℝ)*y j)) = a * (∑ j, Top.mass G i j*y j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [value,mul_add,sum_add_distrib,pull,← sum_mul,Top.rowMass]
  unfold score
  push_cast
  linarith only [congrArg (fun y : ℝ => p.b*y) a,congrArg (fun y : ℝ => p.c*y) b,
    congrArg (fun y : ℝ => p.d*y) c,congrArg (fun y : ℝ => p.e*y) d,
    congrArg (fun y : ℝ => p.f*y) e,congrArg (fun y : ℝ => p.g*y) f,
    congrArg (fun y : ℝ => p.h*y) g,congrArg (fun y : ℝ => p.i*y) h]

lemma scoreOrd (p : Moments) (i : V) (h : p.h = 0) (k : p.i = 0) :
    score G p (some i) =
      p.a+p.b*(4-2*G.low i)+p.c*d G i+p.d*H G (some i) (some i)+
      p.e*(d G i^2+G.low i^2) +
      p.f*(d G i*H G (some i) (some i)+G.low i*u G (some i))+
      p.g*(H G (some i) (some i)^2+u G (some i)^2) +
      ∑ j ∈ univ.erase i, (p.e*G.E i j^2+p.f*(G.E i j*H G (some i) (some j))+
        p.g*H G (some i) (some j)^2) := by
  have a : (H G*H G) (some i) (some i) =
      u G (some i)^2 + ∑ j, H G (some i) (some j)^2 := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    congr 1
    · rw [H,Five.symDB G none (some i),sq]; rfl
    exact sum_congr rfl fun j _ => by rw [H,Five.symDB G (some j) (some i),sq]
  rw [score,h,k,diagT,diagD,ddDiag,a,contractRow]
  simp only [sum_erase_eq_sub (mem_univ i),sum_add_distrib,← mul_sum,Five.zeroE,
    zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  unfold u; ring

lemma scoreBorder (p : Moments) :
    score G p none =
    p.a-2*p.b+3*p.c+p.d*z G+p.e*(9+G.Q 23)+
    p.f*(3*z G+∑ i, G.low i*u G (some i))+
    p.g*(z G^2+∑ i, u G (some i)^2)+
    p.h*(z G*(9+G.Q 23)+∑ i, u G (some i)*g G (some i))+
    p.i*((9+G.Q 23)^2+∑ i, g G (some i)^2) := by
  have a : (H G*D G) none none = ∑ i, k G i*u G i := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [H,Five.symDB G none i,mul_comm]; rfl
  have b : (H G*H G) none none = ∑ i, u G i^2 := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun i _ => by rw [H,Five.symDB G none i,sq]; rfl
  rw [score,show T G none none = -2 by rfl,show D G none none = 3 by rfl,
    show H G none none = z G from u0 G,show (D G*D G) none none = 9+G.Q 23 from g0 G,
    a,b,(highBorder G).1,(highBorder G).2]
  simp only [Fintype.sum_option,k0,kuu,u0,g0]
  ring

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
