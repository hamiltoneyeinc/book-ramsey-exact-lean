module
public import LeapsInBounds.Proofs.BookRamsey915.FivePolynomial

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five

set_option maxHeartbeats 1500000
open Matrix
private lemma signature {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (square : ∀ i j, (B*B) i j = (if i = j then 65 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 12 ∧ (∑ j, K i j) - 2*K i i ≤ 8) :
    ∃ z : ℤ, ∀ p : Poly, Valid p →
      p.a * (Fintype.card ι:ℝ) + p.b*B.trace + p.c*K.trace + p.d*(K*B).trace +
      p.e*(K*K).trace + p.f*((K*B)*K).trace + p.g*((K*K)*K).trace ≤
      p.scale * (2*(z:ℝ)) := by
  let l := sym.eigenvalues
  let k := fun i => (65-l i^2)/4
  let U := (sym.eigenvectorUnitary : Matrix ι ι ℝ)
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (sym.mulVec_eigenvectorBasis j) i
    simpa [U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have ku (i j) : (K*U) i j = U i j * k j := by
    have e : ((B*B)*U) i j = U i j * l j ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i j * l j = _
      rw [bu]; ring
    rw [Matrix.mul_apply] at e
    simp only [square,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
      mul_assoc,← mul_sum] at e
    rw [Matrix.mul_apply]
    dsimp [k]
    linarith only [e]
  have range (j) : 17 ≤ l j ^ 2 ∧ l j ^ 2 ≤ 97 := by
    obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |U i j|) univ_nonempty
    have pos : 0 < |U i j| := by
      by_contra! h
      have nz := (WithLp.ofLp_eq_zero 2).ne.mpr (sym.eigenvectorBasis.orthonormal.ne_zero j)
      apply nz
      funext ind
      change U ind j = 0
      exact abs_nonpos_iff.mp ((mx ind (mem_univ _)).trans h)
    have pt (ind) (_ : ind ∈ univ) :
        |K i ind * U ind j - (if i = ind then K i i * U i j else 0)| ≤
        (K i ind - (if i = ind then K i i else 0)) * |U i j| := by
      by_cases e : i = ind
      · subst ind; simp
      simp only [ite_eq_right e,sub_zero,abs_mul,abs_of_nonneg (off i ind e)]
      exact mul_le_mul_of_nonneg_left (mx ind (mem_univ _)) (off i ind e)
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)
    rw [sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),← sum_mul,sum_sub_distrib,
      sum_ite_eq,ite_eq_left (mem_univ i)] at b
    change |(K*U) i j - _| ≤ _ at b
    rw [ku,mul_comm (K i i),← mul_sub,abs_mul,mul_comm |U i j|] at b
    have r := abs_le.mp (le_of_mul_le_mul_right b pos)
    dsimp [k] at r
    constructor <;> linarith only [r.1,r.2,(rows i).1,(rows i).2]
  have tr (M : Matrix ι ι ℝ) (f : ι → ℝ) (e : ∀ i j, (M*U) i j = U i j*f j) :
      M.trace = ∑ j, f j := by
    have u : star U * U = 1 := Unitary.coe_star_mul_self _
    have v : U * star U = 1 := Unitary.coe_mul_star_self _
    have ind : M*U = U*diagonal f := by ext i j; rw [e,mul_diagonal]
    calc
      M.trace = (star U * (M*U)).trace := by rw [trace_mul_cycle',← Matrix.mul_assoc,v,Matrix.one_mul]
      _ = _ := by rw [ind,← Matrix.mul_assoc,u,Matrix.one_mul,trace_diagonal]
  have prod (M L : Matrix ι ι ℝ) (f g : ι → ℝ)
      (e : ∀ i j, (M*U) i j = U i j*f j) (d : ∀ i j, (L*U) i j = U i j*g j) (i j) :
      (M*L*U) i j = U i j*(f j*g j) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [d,← mul_assoc,← sum_mul]
    change (M*U) i j * g j = _
    rw [e]
  have kk (i j) : (K*K*U) i j = U i j*k j^2 := by rw [prod K K k k ku ku, pow_two]
  let f := fun j => if 0 ≤ l j then (1 : ℝ) else -1
  obtain ⟨r,rr⟩ := even
  let ind := fun j => if 0 ≤ l j then (1 : ℤ) else 0
  have cnt : 2*((((∑ j, ind j) - (r : ℤ)) : ℤ) : ℝ) = ∑ j, f j := by
    have e (j) : f j = 2*(ind j : ℝ)-1 := by unfold f ind; split <;> norm_num
    simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,rr,nsmul_eq_mul]
    push_cast; ring
  unfold f at cnt
  refine ⟨(∑ j, ind j) - (r : ℤ), fun p h => ?_⟩
  have kb := prod K B k l ku bu
  have kbt (i j) : (K*B*U) i j = U i j*(l j*k j) := by rw [kb,mul_comm (k j)]
  have kb2 (i j) : (K*B*K*U) i j = U i j*(l j*k j^2) := by
    rw [prod (K*B) K (fun j => l j*k j) k kbt ku, pow_two,mul_assoc (l j)]
  have k3 (i j) : (K*K*K*U) i j = U i j*k j^3 := by
    rw [prod (K*K) K (fun j => k j^2) k kk ku,pow_succ (k j) 2]
  have lo := sum_le_sum (s := univ) fun j _ => h (l j) (k j) (range j) (by unfold k; ring)
  simp only [sum_add_distrib,← mul_sum,← cnt,← tr B l bu,← tr K k ku,
    ← tr (K*B) (fun j => l j*k j) kbt,← tr (K*B*K) (fun j => l j*k j^2) kb2,
    ← tr (K*K) (fun j => k j^2) kk,← tr (K*K*K) (fun j => k j^3) k3,
    sum_const,card_univ,nsmul_eq_mul] at lo
  rw [mul_comm (Fintype.card ι:ℝ)] at lo
  exact lo

local notation "I" => Option (Fin (4 * 9 + 13))
def score (p : Poly) (B K : Matrix I I ℤ) :=
  p.a*50 + p.b*B.trace + p.c*K.trace + p.d*(K*B).trace +
  p.e*(K*K).trace + p.f*((K*B)*K).trace + p.g*((K*K)*K).trace

theorem integerSignature (G : BookGraph (4 * 9 + 13) 9 (9 + 6))
    (off : ∀ i j, i ≠ j → 0 ≤ G.borderedDeficit i j)
    (rows : ∀ i, (∑ j, G.borderedDeficit i j) ≤ 12 ∧
      (∑ j, G.borderedDeficit i j) - 2*G.borderedDeficit i i ≤ 8) :
    ∃ z : ℤ, ∀ p : Poly, Valid p → score p G.borderedAdjacency G.borderedDeficit ≤
      p.scale * (2*z) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let f := Int.castRingHom ℝ
  have herm : (A.map f).IsHermitian := by
    ext i j; simp [A,f,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  have tr (M : Matrix I I ℤ) : (M.map f).trace = (M.trace:ℝ) := by
    simp [Matrix.trace,f]
  have sq (i j) : (A.map f * A.map f) i j =
      (if i = j then (65:ℝ) else 0) - 4*D.map f i j := by
    rw [← Matrix.map_mul]
    norm_num [A,D,G.gap6_bordered_equations.1,f]
  have nn (i j) (ne : i ≠ j) : 0 ≤ D.map f i j := by
    change 0 ≤ (G.borderedDeficit i j : ℝ)
    exact_mod_cast off i j ne
  have bd (i) : (∑ j, D.map f i j) ≤ 12 ∧ (∑ j, D.map f i j) - 2*D.map f i i ≤ 8 := by
    simp only [Matrix.map_apply,f,Int.coe_castRingHom,D]
    exact_mod_cast rows i
  have n : Fintype.card I = 50 := by simp
  obtain ⟨z,h⟩ := signature _ _ herm (by rw [n]; decide) sq nn bd
  refine ⟨z,fun p a => ?_⟩
  have e := h p a
  simp only [← Matrix.map_mul,tr,n] at e
  unfold score
  exact_mod_cast e

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Five
