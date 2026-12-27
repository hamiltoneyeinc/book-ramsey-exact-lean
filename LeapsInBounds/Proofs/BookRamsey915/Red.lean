module
public import LeapsInBounds.Proofs.BookRamsey915.Reduction

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 1200000
variable {m : ℕ} (G : BookGraph (4*m+13) m (m+6))
local notation "V" => Fin (4*m+13)
local notation "p" => (2*(m : ℤ)+5)
local notation "vN" => (4*(m : ℤ)+13)
namespace CleanSpectrum
noncomputable section
open Matrix

private lemma signature_bounds {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (s c a b d : ℝ)
    (square : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 10 ∧ (∑ j, K i j) - 2*K i i ≤ 6)
    (point : ∀ x k : ℝ, (s^2-40 ≤ x^2 ∧ x^2 ≤ s^2+24) → 4*k = s^2-x^2 →
      let y := c*s*(if 0 ≤ x then 1 else -1)
      c*x+4000*(x*k)+a*(x*k^2)-b*k^2 ≤ y ∧ y ≤ c*x+4000*(x*k)+d*k^2) :
    ∃ z : ℤ,
      c*B.trace+4000*(B*K).trace+a*(B*(K*K)).trace-b*(K*K).trace ≤ c*s*(2*(z:ℝ)) ∧
      c*s*(2*(z:ℝ)) ≤ c*B.trace+4000*(B*K).trace+d*(K*K).trace := by
  let l := sym.eigenvalues
  let k := fun i => (s^2-l i^2)/4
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
  have range (j) : s^2-40 ≤ l j ^ 2 ∧ l j ^ 2 ≤ s^2+24 := by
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
  have lo := sum_le_sum (s := univ) fun j _ => (point (l j) (k j) (range j) (by unfold k; ring)).1
  have hi := sum_le_sum (s := univ) fun j _ => (point (l j) (k j) (range j) (by unfold k; ring)).2
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← cnt,← tr B l bu,
    ← tr (B*K) (fun j => l j*k j) (prod B K l k bu ku),
    ← tr (B*(K*K)) (fun j => l j*k j^2) (prod B (K*K) l (fun j => k j^2) bu kk),
    ← tr (K*K) (fun j => k j^2) kk] at lo hi
  exact ⟨_,lo,hi⟩

private lemma remainder49 (s t k : ℝ) (ss : s^2 = 65) (sl : 8.0622 ≤ s)
    (su : s ≤ 8.063) (tl : 5 ≤ t) (eq : 4*k = s^2-t^2) :
    0 ≤ 130000*s-130000*t-4000*(t*k) ∧
    130000*s-130000*t-4000*(t*k) ≤ 1982*k^2 := by
  have v : (130000*s-130000*t-4000*(t*k))*(s+t)^2 = 16000*(2*s+t)*k^2 := by
    rw [show k = (s^2-t^2)/4 by linarith,show (130000:ℝ) = 2000*s^2 by linarith]
    ring
  have p1 : 0 < (s+t)^2 := pow_pos (by linarith) _
  have b : 16000*(2*s+t) ≤ 1982*(s+t)^2 := by
    nlinarith only [su,tl,mul_nonneg (show 0 ≤ s+t-13.0622 by linarith)
      (show 0 ≤ s+t by linarith)]
  constructor <;> apply le_of_mul_le_mul_right _ p1
  · rw [zero_mul,v]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith only [v,mul_le_mul_of_nonneg_right b (sq_nonneg k)]

private lemma mixed49 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (sym : B.IsHermitian) (even : Even (Fintype.card ι))
    (square : ∀ i j, (B*B) i j = (if i = j then 65 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (rows : ∀ i, (∑ j, K i j) ≤ 10 ∧ (∑ j, K i j) - 2*K i i ≤ 6)
    (tb : B.trace = 188) (mix : -120 ≤ (B*K).trace)
    (norm : (K*K).trace ≤ 318) :
    714000 ≤ 4000*(B*K).trace + 1982*(K*K).trace := by
  let s := Real.sqrt 65
  have ss : s^2 = 65 := Real.sq_sqrt (by norm_num)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have sl : 8.0622 ≤ s := by nlinarith
  have su : s ≤ 8.063 := by nlinarith
  have sq (i j) : (B*B) i j = (if i = j then s^2 else 0) - 4*K i j := by rw [ss,square]
  obtain ⟨z,lo,hi⟩ := signature_bounds B K sym even s 130000 0 1982 1982 sq off rows (by
    intro x k r e
    dsimp only
    split
    · have h := remainder49 s x k ss sl su (by nlinarith [r.1]) e
      constructor <;> linarith only [h.1,h.2,sq_nonneg k]
    have h := remainder49 s (-x) k ss sl su (by nlinarith [r.1]) (by linarith)
    constructor <;> linarith only [h.1,h.2,sq_nonneg k])
  rcases le_or_gt z 11 with left|right
  · have ub : (z : ℝ) ≤ 11 := by exact_mod_cast left
    linarith only [lo,tb,mix,norm,su,mul_le_mul_of_nonneg_left ub sp]
  have lb : 12 ≤ (z : ℝ) := by exact_mod_cast (show 12 ≤ z by omega)
  linarith only [hi,tb,sl,mul_le_mul_of_nonneg_left lb sp]

end
end CleanSpectrum

private def sqRow (i : V) := ∑ j, G.E i j ^ 2
private def tailSum (i : Option V) := ∑ j, G.borderedDeficit i (some j)
private def tailSq (i : Option V) := ∑ j, G.borderedDeficit i (some j)^2
namespace Triple
variable {G : BookGraph (4*m+13) m (m+6)} (H : Triple G)
include H

private lemma wmax (i : V) : G.w i ≤ 6 := by
  have := H.wt i
  have := H.count i
  have b := H.misses i i
  rw [G.loopless] at b
  have := H.bit i
  omega

private lemma q3 : G.Q p = 3 := by
  have f (i) : G.x p i ^ 2 = G.low i := by
    have := H.bit i
    unfold low at *
    rcases this with z|z <;> nlinarith
  simp only [Q,f,H.total]

private lemma second : ∑ i, G.w i^2 ≤ 12*vN-48 := by
  have a := G.swap G.low G.w
  have u (i : V) (_ : i ∈ univ) :
      G.w i^2 ≤ 2*(G.w i * G.act G.low i) - 2*(G.low i * G.act G.w i) + (4*vN-16)*G.low i := by
    have e := H.wt i
    change G.w i ^ 2 ≤ 2*(G.w i*G.q i) - _ + _
    rcases H.bit i with y|y
    · rw [y] at e ⊢
      rw [e]; ring_nf; exact le_rfl
    have r := G.twice G.low 1 (fun j nz => (H.bit j).resolve_left nz) i
    change G.act G.q i = _ - _ * G.q i + _ - G.loss i at r
    rw [H.total,y] at r
    have t : G.act G.w i = 2*G.q i + 2*G.act G.q i := by
      unfold q act
      simp only [H.wt,q,act,mul_add,mul_left_comm _ (2:ℤ),sum_add_distrib,← mul_sum]
    rw [y] at e ⊢
    rw [t,r]
    nlinarith only [e,H.loss_nonneg i,H.count i]
  have b := sum_le_sum u
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,a,H.total] at b
  linarith only [b]

private lemma square_bounds (i : V) :
    G.w i ≤ G.sqRow i ∧ 2*G.sqRow i ≤ G.w i^2 + 4*G.low i := by
  constructor
  · unfold w sqRow
    exact sum_le_sum fun j _ => by
      rcases le_or_gt (G.E i j) 0 with h|h <;> nlinarith
  obtain ⟨c,x,z⟩ := H.clean
  rcases H.bit i with y|y
  · have u := (G.clean_normal_capacity c x z i (by unfold low at y; omega)).2
    have b := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_right (u j) (G.E_nonneg i j)
    simp only [mul_assoc,← pow_two,← mul_sum] at b
    change 2*G.sqRow i ≤ G.w i * G.w i at b
    rw [y]; linarith only [b]
  have xi : G.x p i = -1 := by unfold low at y; omega
  have v := G.clean_neighbourhood c x z i
  rw [xi,((G.three_clean_internal H.size H.three c x z).1 i xi).1] at v
  let f := fun j => G.A c j*G.E i j
  let g := fun j => (1-G.A c j)*G.E i j
  have nf (j) : 0 ≤ f j := mul_nonneg (G.an _ _) (G.E_nonneg _ _)
  have ng (j) : 0 ≤ g j := mul_nonneg (by have := G.zero_one c j; omega) (G.E_nonneg _ _)
  have b (j) (_ : j ∈ univ) : G.E i j^2 ≤ (∑ k, f k)*f j + (∑ k, g k)*g j := by
    have a := mul_le_mul_of_nonneg_right (single_le_sum (s := univ) (f := f)
      (fun k _ => nf k) (mem_univ j)) (nf j)
    have d := mul_le_mul_of_nonneg_right (single_le_sum (s := univ) (f := g)
      (fun k _ => ng k) (mem_univ j)) (ng j)
    have e : G.E i j^2 = f j*f j + g j*g j := by
      unfold f g; rcases G.zero_one c j with t|t <;> rw [t] <;> ring
    exact e.le.trans (add_le_add a d)
  have a := sum_le_sum b
  rw [sum_add_distrib,← mul_sum,← mul_sum] at a
  change G.sqRow i ≤ _ at a
  have gsum : ∑ k, g k = G.w i - ∑ k, f k := by
    simp [f,g,sub_mul,sum_sub_distrib,w]
  rw [gsum] at a
  change 2*(∑ k, f k) = _ at v
  rw [y]
  nlinarith only [v,a,congrArg ((∑ k, f k)* ·) v,congrArg (G.w i * ·) v]

private lemma totals :
    (∑ i, G.w i) = 3*vN-9 ∧ 3*vN-9 ≤ (∑ i, G.sqRow i) ∧ (∑ i, G.sqRow i) ≤ 6*vN-18 := by
  have w : ∑ i, G.w i = 3*vN-9 := by
    change G.W = _
    rw [G.total_mass,H.q3]; omega
  have a := sum_le_sum (s := univ) fun i _ => (H.square_bounds i).1
  have b := sum_le_sum (s := univ) fun i _ => (H.square_bounds i).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,H.total] at b
  have := H.second
  omega

private lemma diagK (i : V) : G.borderedDeficit (some i) (some i) = 3*G.low i := by
  rw [(G.border_diag i).2]
  have := H.bit i
  unfold low at *
  rcases this with t|t <;> nlinarith

private lemma kk (i j : V) :
    G.borderedDeficit (some i) (some j) = G.E i j + (if i = j then 3*G.low i else 0) := by
  by_cases a : i = j
  · subst j; simp [H.diagK,show G.E i i = 0 by simp [E]]
  simp [a,(G.entries i j).2]

private lemma nnK (i j : Option V) : 0 ≤ G.borderedDeficit i j := by
  cases i with
  | none =>
    cases j with
    | none => exact (by decide : (0:ℤ) ≤ 3)
    | some j => exact H.nn j
  | some i =>
    cases j with
    | none => exact H.nn i
    | some j => rw [H.kk]; split <;> have := H.nn i <;> have := G.E_nonneg i j <;> omega

private lemma tails (i : V) :
    G.tailSum (some i) = G.w i+3*G.low i ∧
    G.tailSq (some i) = G.sqRow i+9*G.low i := by
  have sq (j) : G.borderedDeficit (some i) (some j)^2 =
      G.E i j^2 + (if i = j then 9*G.low i else 0) := by
    rw [H.kk]; split
    · subst j
      rw [show G.E i i = 0 by simp [E]]
      rcases H.bit i with a|a <;> rw [a] <;> decide
    simp
  constructor
  · simp [tailSum,H.kk,sum_add_distrib,w]
  simp [tailSq,sq,sum_add_distrib,sqRow]

private lemma rows (i : Option V) :
    (∑ j, G.borderedDeficit i j) ≤ 10 ∧
    (∑ j, G.borderedDeficit i j) - 2*G.borderedDeficit i i ≤ 6 := by
  rw [Fintype.sum_option]
  cases i with
  | none =>
    change 3 + (∑ j, G.low j) ≤ 10 ∧ 3 + (∑ j, G.low j) - 2*3 ≤ 6
    rw [H.total]; decide
  | some i =>
    change G.low i + G.tailSum (some i) ≤ 10 ∧
      G.low i + G.tailSum (some i) - 2*G.borderedDeficit (some i) (some i) ≤ 6
    rw [(H.tails i).1,H.diagK]
    have := H.bit i; have := H.wmax i; omega

private lemma normK :
    3*vN+33 ≤ (G.borderedDeficit * G.borderedDeficit).trace ∧
    (G.borderedDeficit * G.borderedDeficit).trace ≤ 6*vN+24 := by
  let K := G.borderedDeficit
  have row (i) : (K*K) i i = K i none^2 + G.tailSq i := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    have sym (k) : K k i = K i k := (G.border_symm k i).2
    simp only [sym,← pow_two]; rfl
  have n : (K*K) none none = 12 := by
    rw [row]
    change (3:ℤ)^2 + (∑ i, G.low i ^ 2) = 12
    rw [show (∑ i, G.low i ^ 2) = G.Q p by simp [low,Q],H.q3]; decide
  have a (i) : (K*K) (some i) (some i) = G.sqRow i+10*G.low i := by
    rw [row,(H.tails i).2]
    change G.low i^2 + _ = _
    rcases H.bit i with t|t <;> rw [t] <;> ring
  change 3*vN+33 ≤ (K*K).trace ∧ (K*K).trace ≤ 6*vN+24
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,n,a,sum_add_distrib,
    ← mul_sum,H.total]
  have := H.totals
  omega

private lemma mixed :
    (G.borderedAdjacency * G.borderedDeficit).trace = 27-3*vN+2*(∑ i, G.red i) := by
  let B := G.borderedAdjacency
  let K := G.borderedDeficit
  have n : (B*K) none none = -3 := by
    rw [Matrix.mul_apply,Fintype.sum_option]
    change (-2:ℤ)*3 + (∑ i, 1*G.low i) = -3
    simp only [one_mul,H.total]; decide
  have row (i) : (B*K) (some i) (some i) = 7*G.low i + (2*G.red i-G.w i) := by
    have e (j) : B (some i) (some j)*K (some j) (some i) =
        2*(G.A i j*G.E i j) - G.E i j + (if i = j then 6*G.low i else 0) := by
      unfold B K
      by_cases v : i = j
      · subst j
        rw [(G.border_diag i).1,H.diagK,ite_eq_left rfl,show G.E i i = 0 by simp [E]]
        rw [show G.x p i = -G.low i by simp [low]]
        rcases H.bit i with t|t <;> rw [t] <;> ring
      rw [(G.border_symm (some j) (some i)).2,H.kk,(G.entries i j).1,ite_eq_right v,ite_eq_right v,ite_eq_right v]
      ring
    rw [Matrix.mul_apply,Fintype.sum_option]
    simp only [e,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum]
    change 1*G.low i + (2*G.red i - G.w i + 6*G.low i) = _
    ring
  change (B*K).trace = _
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_option,n,row,sum_add_distrib,
    sum_sub_distrib,← mul_sum,H.total]
  have := H.totals
  omega

private lemma sign_cases :
    (m = 9 →
      1194000 ≤ 8000*(∑ i, G.red i) + 1982*(G.borderedDeficit * G.borderedDeficit).trace) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let f := Int.castRingHom ℝ
  have herm : (A.map f).IsHermitian := by
    ext i j; simp [A,f,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  have tr (M : Matrix (Option V) (Option V) ℤ) : (M.map f).trace = (M.trace:ℝ) := by
    simp [Matrix.trace,f]
  have sq (i j) : (A.map f * A.map f) i j =
      (if i = j then (↑(vN+16) : ℝ) else 0) - 4*D.map f i j := by
    rw [← Matrix.map_mul]
    simp [A,D,G.gap6_bordered_equations.1,f]
  have off (i j) (_ : i ≠ j) : 0 ≤ D.map f i j := by
    change 0 ≤ (G.borderedDeficit i j : ℝ)
    exact_mod_cast H.nnK i j
  have rows (i) : (∑ j, D.map f i j) ≤ 10 ∧ (∑ j, D.map f i j) - 2*D.map f i i ≤ 6 := by
    simp only [Matrix.map_apply,f,Int.coe_castRingHom,D]
    exact_mod_cast H.rows i
  have even : Even (Fintype.card (Option V)) := by
    simp only [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+7,by omega⟩
  have a : ∑ i, G.red i ≤ ∑ i, G.w i := sum_le_sum fun i _ => (G.row_bound i i).2
  have b : 0 ≤ ∑ i, G.red i := sum_nonneg fun i _ => (G.row_bound i i).1
  have w := H.totals
  have n := H.normK
  have r := H.mixed
  have t := G.border_traces.1
  rw [H.three] at t
  change (A*D).trace = _ at r
  change A.trace = _ at t
  change _ ≤ (D*D).trace ∧ (D*D).trace ≤ _ at n
  intro hm
  have s : (↑(vN+16) : ℝ) = 65 := by norm_num [hm]
  simp only [s] at sq
  have e := CleanSpectrum.mixed49 (A.map f) (D.map f) herm even sq off rows
    (by rw [tr]; exact_mod_cast (show A.trace = 188 by omega))
    (by rw [← Matrix.map_mul,tr]; exact_mod_cast (show -120 ≤ (A*D).trace by omega))
    (by rw [← Matrix.map_mul,tr]; exact_mod_cast (show (D*D).trace ≤ 318 by omega))
  rw [← Matrix.map_mul,← Matrix.map_mul,tr,tr] at e
  have h : 714000 ≤ 4000*(A*D).trace + 1982*(D*D).trace := by exact_mod_cast e
  change 1194000 ≤ 8000*(∑ i, G.red i) + 1982*(D*D).trace
  omega

end Triple
/-- At order 49 loss three forces a large directed red deficit. -/
theorem forty_nine_three_red (hm : m = 9) (t : G.T p = -3) :
    let R := ∑ i, ∑ j, G.A i j * G.E i j
    let K := G.borderedDeficit
    76 ≤ R ∧ R ≤ 136 ∧ R % 6 = 4 ∧ 1194000 ≤ 8000*R + 1982*(K*K).trace := by
  have H : Triple G := ⟨.inr (.inl hm),t,G.clean_exists hm⟩
  have e := H.sign_cases hm
  have r : (∑ i, G.red i) % 6 = 4 := by
    have z := G.red_residue H.odd
    rw [t] at z
    have v : ((m-1 : ℤ)*(vN*p + -3)) % 6 = 4 := by norm_num [hm]
    exact z.trans v
  have n := H.normK
  have u : ∑ i, G.red i ≤ ∑ i, G.w i := sum_le_sum fun i _ => (G.row_bound i i).2
  have w := H.totals
  exact ⟨show 76 ≤ ∑ i, G.red i by omega,show (∑ i, G.red i) ≤ 136 by omega,r,e⟩

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
