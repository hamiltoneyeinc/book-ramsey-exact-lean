module
public import LeapsInBounds.Proofs.BookRamsey915.Degree
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph

set_option maxHeartbeats 900000

section Multiplicity
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Evaluation at the two square roots agrees on vanishing polynomials.
private lemma pairedRoot (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : (p.map (Int.castRingHom ℝ)).IsRoot x ↔
      (p.map (Int.castRingHom ℝ)).IsRoot (-x) := by
  have e : ∃ a ∈ F, ∃ b ∈ F, (p.map (Int.castRingHom ℝ)).eval x = a+b*x ∧
      (p.map (Int.castRingHom ℝ)).eval (-x) = a-b*x := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,F.intCast_mem a,0,F.zero_mem,by simp⟩
    | add p q hp hq =>
      obtain ⟨a,ha,b,hb,u,v⟩ := hp
      obtain ⟨c,hc,d,hd,w,z⟩ := hq
      refine ⟨_,F.add_mem ha hc,_,F.add_mem hb hd,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,ha,b,hb,u,v⟩ := ih
      refine ⟨_,F.mul_mem hb hx,a,ha,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      constructor <;> ring
  obtain ⟨a,ha,b,hb,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : b = 0
  · simp [z]
  constructor
  · intro h
    exact (hn (show x ∈ F by rw [show x = -a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem (F.neg_mem ha) hb)).elim
  · intro h
    exact (hn (show x ∈ F by rw [show x = a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem ha hb)).elim

private lemma pairedMult (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : rootMultiplicity x (p.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-x) (p.map (Int.castRingHom ℝ)) := by
  by_cases z : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z,Polynomial.map_C,rootMultiplicity_C,rootMultiplicity_C]
  by_cases r : (p.map (Int.castRingHom ℝ)).IsRoot x
  · have s := (pairedRoot F x hx hn p).mp r
    have d := pairedMult F x hx hn p.derivative
    rw [← derivative_map,derivative_rootMultiplicity_of_root r,
      derivative_rootMultiplicity_of_root s] at d
    by_cases q : p.map (Int.castRingHom ℝ) = 0
    · simp [q]
    have := (rootMultiplicity_pos q).mpr r
    have := (rootMultiplicity_pos q).mpr s
    omega
  rw [rootMultiplicity_eq_zero r,rootMultiplicity_eq_zero (mt (pairedRoot F x hx hn p).mpr r)]
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt z

private lemma pairedCount (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (F : Subfield ℝ) (x : ℝ)
    (hx : x^2 ∈ F) (hn : x ∉ F) :
    #{i | x = h.eigenvalues i} = #{i | -x = h.eigenvalues i} := by
  have e := pairedMult F x hx hn A.charpoly
  rw [← Matrix.charpoly_map,← count_roots,← count_roots,h.roots_charpoly_eq_eigenvalues,
    Multiset.count_map,Multiset.count_map] at e
  simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq] at e
  simpa [Finset.card,Finset.filter] using e

end Multiplicity

section Compression
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma frobenius (U : Matrix ι ι ℝ)
    (col : ∀ i j, ∑ k, U k i * U k j = if i = j then 1 else 0)
    (f : ι → ℝ) :
    ∑ i, ∑ j, (∑ k, U i k * f k * U j k)^2 = ∑ k, f k^2 := by
  have parseval (v : ι → ℝ) : ∑ j, (∑ k, v k * U j k)^2 = ∑ k, v k^2 := by
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [mul_mul_mul_comm (v k) (U _ k),← mul_sum,col]
    simp
  simp_rw [parseval (fun k => U _ k * f k)]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [pow_two,mul_mul_mul_comm (U _ k) (f k),← sum_mul,col,ite_true,one_mul]

-- The subspace with square S has trace zero. Restrict its shifted
-- operator to the rows and columns outside the clean set.
private lemma compress (A : Matrix ι ι ℤ) (C : Finset ι) (S : ℤ)
    (size : S = (Fintype.card ι : ℤ)+15) (hs : 0 < S) (irr : Irrational (Real.sqrt S))
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then S else 0)
    (row : ∀ i ∈ C, ∀ j, A i j ^ 2 = if i = j then 16 else 1)
    (diag : ∀ i ∈ C, A i i = 4) :
    ∃ d : ℤ, Even d ∧ 18*A.trace + (S+81)*d ≤ (A*A).trace + 81*(Fintype.card ι : ℤ) ∧
      0 ≤ (S+16)*d + (C.card : ℤ)^2 - (2*S+33)*C.card := by
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let s := Real.sqrt S
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast hs.le)
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  let P := univ.filter fun i => s = l i
  let N := univ.filter fun i => -s = l i
  have cnt : P.card = N.card := by
    apply pairedCount A h (Rat.castHom ℝ).fieldRange
    · exact ⟨S,by simp [ss]⟩
    · rintro ⟨q,hq⟩
      exact irr.ne_rat q hq.symm
  let d : ℤ := 2*P.card
  have col (i j) : ∑ k, U k i*U k j = if i = j then 1 else 0 := by
    have e : star U * U = 1 := Unitary.coe_star_mul_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have ort (i j) : ∑ k, U i k*U j k = if i = j then 1 else 0 := by
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (h.mulVec_eigenvectorBasis j) i
    rw [mul_comm (U i j)]
    simpa [B,U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct] using e
  have rep (i j) : ∑ k, U i k * l k * U j k = B i j := by
    simp_rw [← bu]
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    have a : B*U*star U = B := by rw [Matrix.mul_assoc,e,Matrix.mul_one]
    simpa only [Matrix.mul_apply,Matrix.star_apply,star_trivial] using congrArg (· i j) a
  have sumSq : ∑ k, l k^2 = ((A*A).trace : ℝ) := by
    rw [← frobenius U col l]
    simp only [rep,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have a : B j i = B i j := by simpa [B,Matrix.conjTranspose_apply] using congrArg (· i j) h.eq
    change B i j ^ 2 = B i j * B j i
    rw [a,pow_two]
  have sumL : ∑ k, l k = (A.trace : ℝ) := by
    simpa [Matrix.trace,l] using h.trace_eq_sum_eigenvalues.symm
  let f := fun k => if l k ^ 2 = (S : ℝ) then l k + 4 else 0
  have moments (g : ℝ → ℝ) :
      ∑ k, (if l k^2 = (S : ℝ) then g (l k) else 0) = (P.card : ℝ)*(g s+g (-s)) := by
    have e (k) : (if l k^2 = (S : ℝ) then g (l k) else 0) =
        (if s = l k then g s else 0) + (if -s = l k then g (-s) else 0) := by
      by_cases a : s = l k
      · rw [← a]; simp [ss,show -s ≠ s by linarith]
      by_cases b : -s = l k
      · rw [← b]; simp [ss,show s ≠ -s by linarith]
      have c : l k^2 ≠ (S : ℝ) := by
        intro z
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ss.trans z.symm) with t|t
        · exact a t
        exact b (by linarith)
      simp [a,b,c]
    simp only [e,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    change (P.card : ℝ)*_ + (N.card : ℝ)*_ = _
    rw [← cnt,mul_add]
  have fl : ∑ k, f k^2 = ((S : ℝ)+16)*d := by
    simp only [f,ite_pow,show (0 : ℝ)^2 = 0 by norm_num]
    rw [moments (fun x => (x+4)^2)]
    dsimp [d]; push_cast; linear_combination 2*(P.card : ℝ)*ss
  refine ⟨d,⟨P.card,by simp [d,two_mul]⟩,?_,?_⟩
  · have near := sum_le_sum (s := univ) (fun k _ =>
      show (if l k^2 = (S : ℝ) then (l k-9)^2 else 0) ≤ l k^2-18*l k+81 by
        split <;> nlinarith [sq_nonneg (l k-9)])
    rw [moments (fun x => (x-9)^2)] at near
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul] at near
    have u : 18*(A.trace : ℝ) + ((S : ℝ)+81)*d ≤
        ((A*A).trace : ℝ) + 81*(Fintype.card ι : ℝ) := by
      dsimp [d]; push_cast; linear_combination near - 2*(P.card : ℝ)*ss
    exact_mod_cast u
  let F := fun i j => ∑ k, U i k*f k*U j k
  have sym (i j) : F i j = F j i := sum_congr rfl fun k _ => by ring
  have value (i) (hi : i ∈ C) (j) :
      F i j ^ 2 = (1 : ℝ) + (if i = j then 63 else 0) := by
    have e (k) : U i k * f k = U i k * l k + 4*U i k := by
      have a : ((B*B)*U) i k = U i k * l k ^ 2 := by
        rw [Matrix.mul_assoc,Matrix.mul_apply]
        simp_rw [bu,← mul_assoc,← sum_mul]
        change (B*U) i k * l k = _
        rw [bu]; ring
      have b (j) : (B*B) i j = if i = j then (S : ℝ) else 0 := by
        rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm]
        simp [sq i hi]
      rw [Matrix.mul_apply] at a
      simp only [b,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at a
      unfold f
      split
      · ring
      · rename_i ne
        have z : U i k = 0 := (mul_eq_zero.mp (show U i k * (l k^2-S) = 0 by linarith)).resolve_right
          (sub_ne_zero.mpr ne)
        rw [z]; ring
    simp only [F,e,add_mul,mul_assoc (4 : ℝ),sum_add_distrib,rep,← mul_sum,ort]
    by_cases z : i = j
    · subst j; norm_num [B,diag i hi]
    simp [B,z,← Int.cast_pow,row i hi]
  have rc : ∑ i ∈ C, ∑ j, F i j^2 = (C.card : ℝ)*(Fintype.card ι + 63 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib]
  have cc : ∑ i ∈ C, ∑ j ∈ C, F i j^2 = (C.card : ℝ)*(C.card + 63 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib,hi]
  have z : ∑ i ∈ C, ∑ j ∈ Cᶜ, F i j^2 ≤ ∑ j ∈ Cᶜ, ∑ i, F j i^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simp_rw [sym _ j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have full : ∑ i, ∑ j, F i j^2 = ((S : ℝ)+16)*d := (frobenius U col f).trans fl
  have u := sum_add_sum_compl C (fun i => ∑ j, F i j^2)
  have v := sum_congr (s₁ := C) rfl (fun i _ => sum_add_sum_compl C (fun j => F i j^2))
  rw [sum_add_distrib] at v
  have bound : 0 ≤ ((S : ℝ)+16)*d + (C.card : ℝ)^2 -
      (2*(Fintype.card ι : ℝ)+63)*C.card := by linarith only [rc,cc,z,full,u,v]
  rw [size]; exact_mod_cast (show 0 ≤ ((Fintype.card ι : ℝ)+15+16)*d + (C.card : ℝ)^2 -
      (2*((Fintype.card ι : ℝ)+15)+33)*C.card by rw [size] at bound; push_cast at bound; linarith only [bound])

end Compression

variable {N m n : ℕ}

private lemma two_terms {α : Type} [DecidableEq α] {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    f i + f j ≤ ∑ k ∈ s, f k := by
  rw [← add_sum_erase _ _ hi]
  exact add_le_add_right (single_le_sum (f := f) (fun k hk => h k (mem_of_mem_erase hk))
    (mem_erase.mpr ⟨ne.symm, hj⟩)) _

private lemma eqrow {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma row0 {α : Type} {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0)
    {i : α} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum h hi).trans hs.le) (h i hi)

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

private lemma convex (a : ℤ) : 0 ≤ a^2 + a := by
  rcases show a ≤ -1 ∨ 0 ≤ a by omega with e|e <;> nlinarith


private abbrev Orders (m : ℕ) := m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15
private abbrev NonSquare (m : ℕ) := m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15

private lemma allOrders (s : NonSquare m) : Orders m := by unfold NonSquare at s; unfold Orders; omega

-- Bordering the signed adjacency matrix removes the constant term in its square.
def B : Option V → Option V → ℤ
  | none, none => -2
  | none, some _ | some _, none => 1
  | some i, some j => 2*G.A i j - 1 + if i = j then 5+2*G.x p i else 0

def K : Option V → Option V → ℤ
  | none, none => 3
  | none, some i | some i, none => -G.x p i
  | some i, some j => G.E i j - if i = j then G.x p i^2 + 4*G.x p i else 0

lemma symB (i j) : G.B i j = G.B j i := by
  cases i <;> cases j <;> simp only [B]
  rw [G.symm]; split_ifs <;> simp_all
lemma symK (i j) : G.K i j = G.K j i := by
  cases i <;> cases j <;> simp only [K]
  rw [G.E_symm]; split_ifs <;> simp_all

private lemma border (i : V) :
    ∑ k, G.B (some i) k * G.B k none = -4*G.K (some i) none := by
  rw [Fintype.sum_option]
  simp only [B,K,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,
    ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ + (2*G.deg i - _ + _) = _
  rw [G.dx]
  push_cast; ring

lemma squareB (i j) :
    ∑ k, G.B i k * G.B k j = (if i = j then vN+16 else 0) - 4*G.K i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [Fintype.sum_option,B,K]; ring
    | some j =>
      simp only [reduceCtorEq,ite_false,zero_sub,← neg_mul]
      rw [G.symK,← G.border]
      exact sum_congr rfl fun k _ => by rw [G.symB none k,G.symB k (some j),mul_comm]
  | some i =>
    cases j with
    | none => simpa using G.border i
    | some j =>
      let a := fun k => 5+2*G.x p k
      have prod (k : V) : G.B (some i) (some k) * G.B (some k) (some j) =
          4*(G.A i k*G.A k j)-2*G.A i k-2*G.A k j+1 +
          (if i = k then a i * G.B (some k) (some j) else 0) +
          (if k = j then (2*G.A i k-1)*a j else 0) := by
        simp only [B,a]
        split_ifs <;> subst_vars <;> ring
      have col : ∑ k, G.A k j = G.deg j := sum_congr rfl fun k _ => G.symm k j
      rw [Fintype.sum_option]
      simp only [prod,sum_add_distrib,sum_sub_distrib,← mul_sum,col,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,Option.some.injEq]
      change _ + (4*G.A2 i j - 2*G.deg i - _ + _ + _ + _) = _
      rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,G.dx,G.dx]
      simp only [B,K,a]
      push_cast
      by_cases e : i = j
      · subst j
        simp [G.loopless]; ring
      simp only [ite_eq_right e]; ring

private def clean := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0
private def sc : ℤ := G.clean.card

private lemma scMax : G.sc ≤ vN := by
  have a := card_le_univ G.clean
  simp only [Fintype.card_fin] at a
  unfold sc
  omega

private lemma zeroK {i : V} (hi : i ∈ G.clean) (j) : G.K (some i) j = 0 := by
  obtain ⟨x0,w0⟩ := (mem_filter.mp hi).2
  cases j with
  | none => simp [K,x0]
  | some j =>
    have u : G.E i j ≤ G.w i := single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
    have e : G.E i j = 0 := le_antisymm (u.trans w0.le) (G.E_nonneg i j)
    simp [K,e,x0]

private lemma traceB : ∑ i, G.B i i = 4*vN + 2*G.T p - 2 := by
  rw [Fintype.sum_option]
  simp [B,G.loopless,sum_add_distrib,← mul_sum,T]
  ring

private lemma traceK : ∑ i, G.K i i = 3 - G.Q p - 4*G.T p := by
  rw [Fintype.sum_option]
  simp [K,G.ed,sum_add_distrib,← mul_sum,T,Q]
  ring

private lemma compression (size : NonSquare m) :
    ∃ d : ℤ, Even d ∧ 18*(4*vN + 2*G.T p - 2) + (vN+97)*d ≤
      (vN+1)*(vN+97) - 4*(3-G.Q p-4*G.T p) ∧
      0 ≤ (vN+32)*d + G.sc^2 - (2*vN+65)*G.sc := by
  let A := Matrix.of G.B
  let C := G.clean.image (some : V → Option V)
  have sizeA : vN+16 = (Fintype.card (Option V) : ℤ)+15 := by simp; ring
  have irr : Irrational (Real.sqrt (↑(vN+16) : ℝ)) := by
    rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
    rintro ⟨a,ha⟩
    rcases size with h|h|h|h <;> rw [h] at ha <;> norm_num at ha
    · rcases le_or_gt a (-8) with l|l <;> rcases le_or_gt a 7 with b|b <;> nlinarith
    · rcases le_or_gt a (-9) with l|l <;> rcases le_or_gt a 8 with b|b <;> nlinarith
    · rcases le_or_gt a (-9) with l|l <;> rcases le_or_gt a 8 with b|b <;> nlinarith
    · rcases le_or_gt a (-10) with l|l <;> rcases le_or_gt a 9 with b|b <;> nlinarith
  have sym : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [A,Matrix.conjTranspose_apply,G.symB j i]
  have aa (i j) : (A*A) i j = (if i = j then vN+16 else 0) - 4*G.K i j := G.squareB i j
  have sq (i) (hi : i ∈ C) (j) : (A*A) i j = if i = j then vN+16 else 0 := by
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    rw [aa,G.zeroK hc]; ring
  have diag (i) (hi : i ∈ C) : A i i = 4 := by
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    simp [A,B,G.loopless,(mem_filter.mp hc).2.1]
  have row (i) (hi : i ∈ C) (j) : A i j ^ 2 = if i = j then 16 else 1 := by
    by_cases ne : i = j
    · subst j; rw [diag i hi]; norm_num
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    cases j with
    | none => simp [A,B]
    | some j =>
      have u : i ≠ j := by simpa using ne
      rcases G.zero_one i j with a|a <;> norm_num [A,B,u,a]
  have t : A.trace = 4*vN+2*G.T p-2 := G.traceB
  have t2 : (A*A).trace = (vN+1)*(vN+16) - 4*(3-G.Q p-4*G.T p) := by
    simp only [Matrix.trace,Matrix.diag_apply,aa,ite_true,sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul,← mul_sum,G.traceK]
    linear_combination -(vN+16)*sizeA
  obtain ⟨d,ev,u,v⟩ := compress A C (vN+16) sizeA (by omega) irr sym sq row diag
  have c : (C.card : ℤ) = G.sc := by
    simp [C,sc,card_image_of_injective _ (Option.some_injective _)]
  rw [t,t2] at u
  rw [c] at v
  exact ⟨d,ev,by linarith only [u,sizeA],by linarith only [v]⟩

private lemma evenW (size : Orders m) (i : V) : G.w i % 2 = 0 := by
  apply (G.gap6_odd_deficit_parity _ i).1
  rcases size with h|h|h|h|h <;> rw [h] <;> decide

private lemma aboveThree (size : Orders m) (j : V) (hj : G.x p j ≠ -3) :
    2 - (if j ∈ G.clean then 2 else 0) ≤ G.w j := by
  have b := (G.gap6_odd_reduction size).1 j
  have w := G.w_nonneg j
  have e := G.evenW size j
  split
  · omega
  rename_i a
  by_contra! h
  have z : G.w j = 0 := by omega
  have off : G.x p j = -2 := by
    have := (G.gap6_odd_reduction size).2.2.2.2.1 j
    simp [clean,z] at a
    omega
  have sq := (G.gap6_odd_reduction size).2.2.2.2.2 j off
  have f (k : V) : G.E j k = 0 :=
    row0 (f := G.E j) (fun u _ => G.E_nonneg j u) z (mem_univ k)
  have qt : 0 ≤ G.Q p + G.T p := by
    rw [Q,T,← sum_add_distrib]
    exact sum_nonneg fun _ _ => convex _
  simp [f] at sq
  omega

-- At offset −3 the deficit away from the closed neighbourhood
-- is bounded by the second moment in the distinguished row.
private lemma farMass (size : Orders m) (i : V) (hi : G.x p i = -3) :
    let M := G.W - G.w i - ∑ j, G.A i j * G.w j
    M ≤ 4*G.w i ∧ 6*M ≤ 3*vN+3*G.T p-18 ∧ G.w i ≤ -G.T p-3 ∧
    (G.w i = 0 → ∀ j, i ≠ j → G.x p j ≠ -3) := by
  have range := (G.gap6_odd_reduction size).1
  have h (j : V) (_ : j ∈ univ) :
      G.x p j^2 + G.x p j - (G.A i j * G.x p j^2 + G.A i j * G.x p j) ≤
          -2*G.x p j + 2*(G.A i j*G.x p j) ∧
      6*(-(G.E i j * G.x p j) - G.E i j) ≤
        G.E i j^2 + 6*(G.x p j^2 + G.x p j) - (if i = j then 36 else 0) ∧
      -(G.E i j * G.x p j) ≤ 3*G.E i j := by
    have hj := range j
    refine ⟨?_,?_,by nlinarith only [mul_le_mul_of_nonneg_left hj.1 (G.E_nonneg i j)]⟩
    · rcases G.zero_one i j with u|u <;> rw [u] <;> nlinarith [hj.1,hj.2]
    by_cases ne : i = j
    · subst j; rw [hi,G.ed,ite_eq_left rfl]; decide
    rw [ite_eq_right ne]
    obtain ⟨hl,hu⟩ := hj
    interval_cases G.x p j <;> nlinarith [sq_nonneg (G.E i j - 6),
      sq_nonneg (G.E i j - 3),G.E_nonneg i j]
  have l := sum_le_sum (s := univ) fun j a => (h j a).1
  have b := sum_le_sum (s := univ) fun j a => (h j a).2.1
  have t := sum_le_sum (s := univ) fun j a => (h j a).2.2
  simp only [sum_sub_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,
    sum_ite_eq,mem_univ,ite_true] at l b t
  change G.Q p + G.T p - (G.U p i + G.S p i) ≤ -2*G.T p + 2*G.S p i at l
  change 6*(-G.R p i-G.w i) ≤ (∑ j, G.E i j^2) + 6*(G.Q p + G.T p) - 36 at b
  change -G.R p i ≤ 3*G.w i at t
  have awi := G.aw i
  have wi := G.rowW i
  obtain ⟨base,cap,cut⟩ := G.gap6_neighborhood_cut i
  rw [hi] at awi wi cut
  have red : (∑ j, G.A i j*G.E i j) ≤ G.w i :=
    sum_le_sum fun j _ => mul_le_of_le_one_left (G.E_nonneg i j) (by have := G.zero_one i j; omega)
  have q (j : V) (_ : j ∈ univ) : 0 ≤ G.x p j^2 + G.x p j := convex _
  have s := single_le_sum q (mem_univ i)
  rw [hi,sum_add_distrib] at s
  change (-3:ℤ)^2 + -3 ≤ G.Q p + G.T p at s
  have a : G.T p + 3 ≤ G.S p i := by
    have u (j : V) (_ : j ∈ univ) :
        G.x p j + (if i = j then 3 else 0) ≤ G.A i j * G.x p j := by
      by_cases ne : i = j
      · subst j; simp [hi,G.loopless]
      rcases G.zero_one i j with z|z <;> simp [ne,z,(range j).2]
    simpa [sum_add_distrib,T,S] using sum_le_sum u
  refine ⟨?_,?_,by linarith only [wi,a],?_⟩
  · linarith only [G.totalW,awi,wi,s,t,l]
  · linarith only [G.totalW,awi,wi,s,b,l,cut,cap,red]
  intro zero j ne xj
  have v := two_terms q (mem_univ i) (mem_univ j) ne
  rw [hi,xj,sum_add_distrib] at v
  change (-3:ℤ)^2 + -3 + ((-3)^2 + -3) ≤ G.Q p + G.T p at v
  have f (k : V) : G.E i k = 0 :=
    row0 (f := G.E i) (fun u _ => G.E_nonneg i u) zero (mem_univ k)
  simp [f,zero] at cut base
  linarith only [v,cut,base]

private lemma missedMass (i : V)
    (floor : ∀ j, i ≠ j → 2 - (if j ∈ G.clean then 2 else 0) ≤ G.w j) :
    ↑(4*m+13)*2 - 2*G.deg i - 2 - G.sc*2 ≤ G.W - (∑ j, G.A i j * G.w j) - G.w i := by
  have b (j : V) (_ : j ∈ univ) :
      2 - 2*G.A i j - (if i = j then 2 else 0) - (if j ∈ G.clean then 2 else 0) ≤
        G.w j - G.A i j * G.w j - (if i = j then G.w i else 0) := by
    by_cases ne : i = j
    · subst j; rw [G.loopless]; split_ifs <;> omega
    rw [ite_eq_right ne,ite_eq_right ne]
    rcases G.zero_one i j with u|u <;> rw [u] <;> split_ifs <;> have := floor j ne <;> split_ifs at this <;> omega
  have l := sum_le_sum b
  simp only [sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true,← sum_filter,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,filter_mem_eq_inter,univ_inter] at l
  exact l

private lemma cleanLower (size : Orders m) (i : V) (hi : G.x p i = -3)
    (floor : ∀ j, i ≠ j → 2 - (if j ∈ G.clean then 2 else 0) ≤ G.w j) :
    vN+20-G.T p ≤ 4*G.sc ∧ vN+19+4*G.T p ≤ 2*G.sc := by
  have l := G.missedMass i floor
  rw [G.dx,hi] at l
  push_cast at l
  obtain ⟨a,c,d,_⟩ := G.farMass size i hi
  constructor <;> linarith only [a,c,d,l]

private lemma noLargeClean (size : NonSquare m)
    (a : vN+20-G.T p ≤ 4*G.sc) (b : vN+19+4*G.T p ≤ 2*G.sc) : False := by
  obtain ⟨d,_,r,u⟩ := G.compression size
  have q : G.Q p ≤ -3*G.T p := by
    rw [Q,T,mul_sum]
    apply sum_le_sum
    intro i _
    obtain ⟨l,h⟩ := (G.gap6_odd_reduction (allOrders size)).1 i
    nlinarith
  have t := (G.gap6_odd_reduction (allOrders size)).2.2.2.1
  have maxC := G.scMax
  have low : (m = 7 → 16 ≤ G.sc) ∧ (m = 9 → 18 ≤ G.sc) ∧
      (m = 11 → 20 ≤ G.sc) ∧ (m = 15 → 26 ≤ G.sc) := by omega
  rcases size with h|h|h|h
  · have l := low.1 h
    subst m
    norm_num at r u q a maxC
    linarith only [r,u,q,a,l,maxC,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr maxC)]
  · have l := low.2.1 h
    subst m
    norm_num at r u q a maxC
    linarith only [r,u,q,a,l,maxC,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr maxC)]
  · have l := low.2.2.1 h
    subst m
    norm_num at r u q a maxC
    linarith only [r,u,q,a,l,maxC,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr maxC)]
  · have l := low.2.2.2 h
    subst m
    norm_num at r u q a maxC
    linarith only [r,u,q,a,l,maxC,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr maxC)]

theorem degree_floor_nonsquare (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15) (i : V) :
    -2 ≤ G.x p i := by
  have s := allOrders size
  have pos (j : V) : 2 - (if j ∈ G.clean then 2 else 0) ≤ G.w j := by
    by_cases u : G.x p j = -3
    · by_contra! h
      have z : G.w j = 0 := by
        have := G.evenW s j
        have := G.w_nonneg j
        split_ifs at h <;> omega
      obtain ⟨a,b⟩ := G.cleanLower s j u (fun k ne =>
        G.aboveThree s k ((G.farMass s j u).2.2.2 z k ne))
      exact G.noLargeClean size a b
    exact G.aboveThree s j u
  by_contra! h
  have u : G.x p i = -3 := by have := (G.gap6_odd_reduction s).1 i; omega
  obtain ⟨a,b⟩ := G.cleanLower s i u (fun j _ => pos j)
  exact G.noLargeClean size a b

private lemma rLower (i : V) (b : ℤ) (hb : ∀ j, i ≠ j → b ≤ G.x p j) : b * G.w i ≤ G.R p i := by
  rw [w, R, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j; simp [G.ed]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb j e) (G.E_nonneg i j)

private lemma off (i : V) : G.x p i ^ 2 + G.x p i ≤ G.Q p + G.T p := by
  unfold Q T
  rw [← sum_add_distrib]
  exact single_le_sum (f := fun j => G.x p j ^ 2 + G.x p j) (fun k _ => convex _) (mem_univ i)

private lemma fullFloor (size : Orders m) (empty : G.sc = 0) (v : V) :
    -1 ≤ G.x p v := by
  obtain ⟨range,_,oddT,_,_⟩ := G.gap6_odd_reduction size
  have mx (j : V) := (range j).2
  have min2 (j : V) : -2 ≤ G.x p j := by
    by_contra! h
    have low : G.x p j = -3 := by have := range j; omega
    by_cases zero : ∃ i, G.x p i = -3 ∧ G.w i = 0
    · obtain ⟨i,hi,wi⟩ := zero
      have := (G.cleanLower size i hi (fun k ne =>
        G.aboveThree size k ((G.farMass size i hi).2.2.2 wi k ne))).1
      have := (G.gap6_odd_reduction size).2.2.2.1
      omega
    have floor (k : V) (_ : j ≠ k) : 2 - (if k ∈ G.clean then 2 else 0) ≤ G.w k := by
      by_cases neg : G.x p k = -3
      · have : G.w k ≠ 0 := fun u => zero ⟨k,neg,u⟩
        have := G.evenW size k
        have := G.w_nonneg k
        split <;> omega
      exact G.aboveThree size k neg
    have := (G.cleanLower size j low floor).1
    have := (G.gap6_odd_reduction size).2.2.2.1
    omega
  have all2 (j : V) : 2 ≤ G.w j := by
    have z : G.clean = ∅ := card_eq_zero.mp (by unfold sc at empty; omega)
    simpa [z] using G.aboveThree size j (by have := min2 j; omega)
  have ub : m ≤ 15 := by unfold Orders at size; omega
  by_contra! hv
  have qt : 2 ≤ G.Q p + G.T p := by
    nlinarith [G.off v, show G.x p v ≤ -2 by omega]
  have nonedge (i : V) (b : ℤ) (floor : ∀ j, 2+b*G.x p j ≤ G.w j) :
      2 * (∑ j, G.A i j * G.w j) ≤ 2 * (3*(vN-G.Q p) - G.w i -
      2*(vN - (p + G.x p i) - 1) - b*(G.T p - G.S p i - G.x p i)) := by
    have pt (j : V) : G.A i j * G.w j ≤ G.w j - 2 - b*G.x p j + 2*G.A i j +
        b*(G.A i j * G.x p j) + (if i = j then 2 + b*G.x p i - G.w i else 0) := by
      by_cases h : i = j
      · subst j; rw [ite_eq_left rfl, G.loopless]; exact le_of_eq (by ring)
      rw [ite_eq_right h]
      rcases G.zero_one i j with a|a <;> rw [a] <;> linarith [floor j]
    have hl := sum_le_sum (s := univ) (fun j _ => pt j)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true] at hl
    change _ ≤ G.W - ↑(4*m+13) * 2 - b*G.T p + 2*G.deg i + b*G.S p i +
      (2 + b*G.x p i - G.w i) at hl
    rw [G.totalW, G.dx] at hl
    push_cast at hl
    linarith only [hl]
  have us (i : V) : 0 ≤ G.U p i + G.S p i := by
    rw [U,S,← sum_add_distrib]
    exact sum_nonneg fun j _ => by rw [← mul_add]; exact mul_nonneg (G.a0 i j) (convex _)
  have budget2 : 3*G.Q p + ∑ j, (G.w j - 2) = vN := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 3*G.Q p + (G.W - _) = _
    rw [G.totalW]; push_cast; ring
  have nn (j : V) (_ : j ∈ univ) : 0 ≤ G.w j - 2 := sub_nonneg.mpr (all2 j)
  have bound (i : V) : 3*G.Q p + G.w i - 2 ≤ vN := by
    have := single_le_sum (f := fun j => G.w j - 2) nn (mem_univ i)
    omega
  have up (i : V) : G.w i ≤ 3 - G.x p i - G.x p i ^ 2 - G.T p := by
    have hpt (j : V) : G.x p j - (if i = j then G.x p i else 0) ≤ G.A i j * G.x p j := by
      by_cases he : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with a|a <;> simp [he, a, mx j]
    have hs : G.T p - G.x p i ≤ G.S p i := by
      simpa [sum_sub_distrib, T, S] using sum_le_sum (s := univ) (fun j _ => hpt j)
    linarith [G.rowW i]
  have strong (i : V) := nonedge i 0 (fun j => by simpa using all2 j)
  have ev : G.x p v = -2 := by have := min2 v; omega
  have lb (i : V) (hi : G.x p i = -2) :
      vN - 3 + 2*G.Q p + 2*(G.U p i + G.S p i) ≤ -4*G.R p i := by
    have a := strong i
    have b := G.aw i
    have c := G.rowW i
    rw [hi] at a b c
    linarith only [a,b,c]
  have wu := up v
  rw [ev] at wu
  by_cases h : ∃ j, v ≠ j ∧ G.x p j = -2
  · obtain ⟨j,ne,ej⟩ := h
    have pair := two_terms nn (mem_univ v) (mem_univ j) ne
    have pairq := two_terms (f := fun k => G.x p k ^ 2 + G.x p k) (fun k _ => convex _)
      (mem_univ v) (mem_univ j) ne
    rw [sum_add_distrib,ev,ej] at pairq
    change _ ≤ G.Q p + G.T p at pairq
    have r (i : V) := G.rLower i (-2) (fun k _ => min2 k)
    have b1 := lb v ev
    have b2 := lb j ej
    have h1 := r v
    have h2 := r j
    have u1 := us v
    have u2 := us j
    have w1 := G.evenW size v
    have w2 := G.evenW size j
    have l := oddT
    have ue := up j
    rw [ej] at ue
    have tight : G.Q p + G.T p = 4 := by omega
    have pt (k : V) (_ : k ∈ univ) :
        (if v = k then (2 : ℤ) else 0) + (if j = k then 2 else 0) ≤ G.x p k ^ 2 + G.x p k := by
      by_cases a : v = k
      · subst k; simp [ne.symm,ev]
      by_cases b : j = k
      · subst k; simp [ne,ej]
      simpa [a,b] using convex (G.x p k)
    have rr : -G.w v - G.E v j ≤ G.R p v := by
      have delta : G.E v j = ∑ k, if j = k then G.E v j else 0 := by simp
      rw [w,R,← sum_neg_distrib,delta,← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      have e := eqrow pt (by simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
                             exact tight.le) hk
      by_cases a : v = k
      · subst k; simp [G.ed,ne.symm]
      by_cases b : j = k
      · subst k; rw [ite_eq_left rfl,ej]; linarith
      rw [ite_eq_right a,ite_eq_right b] at e
      rw [ite_eq_right b]
      have : -1 ≤ G.x p k := by nlinarith
      linarith [mul_le_mul_of_nonneg_left this (G.E_nonneg v k)]
    have common : G.T p ≤ G.S p v + G.S p j + 2*G.A2 v j := by
      rw [T,S,S,A2,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      rw [G.symm k j]
      rcases G.zero_one v k with a|a <;> rcases G.zero_one j k with b|b <;>
        rw [a,b] <;> linarith only [mx k,min2 k]
    have sq := G.A2_eq p v j
    rw [ev,ej,ite_eq_right ne,(G.params).1,(G.params).2.1] at sq
    have row := G.rowW v
    have row' := G.rowW j
    rw [ev] at row
    rw [ej] at row'
    rcases G.zero_one v j with a|a <;> rw [a] at sq <;> norm_num at sq row row' <;> omega
  · push Not at h
    have r := G.rLower v (-1) (by intro j ne; have := h j ne; have := min2 j; omega)
    have := bound v
    have := lb v ev
    have := us v
    omega


theorem two_degrees_of_positive_rows (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    (∀ i, G.x p i = -1 ∨ G.x p i = 0) ∧
    (G.T p = -3 ∨ G.T p = -5 ∨ G.T p = -7) ∧
    G.T p ^ 2 ≤ vN ∧ ∀ i, G.x p i = -1 → -G.T p - 1 ≤ G.w i := by
  have empty : G.clean = ∅ := by
    ext i
    simp [clean]
    exact floor i
  obtain ⟨r,_,t,n,_⟩ := G.gap6_odd_reduction size
  have two (i : V) : G.x p i = -1 ∨ G.x p i = 0 := by
    have := G.fullFloor size (by simp [sc,empty]) i
    have := r i
    omega
  have b := G.gap6_odd_two_degrees size two floor
  have h : m ≤ 15 := by omega
  have l : -8 ≤ G.T p := by by_contra! e; nlinarith [b.1]
  exact ⟨two,by omega,b⟩

-- A zero row prescribes the amount of every other row seen by its neighbourhood.
private lemma cleanBalance (c : V) (x0 : G.x p c = 0) (w0 : G.w c = 0)
    (i : V) (low : G.x p i = -1 ∨ G.x p i = 0) :
    2*(∑ j, G.E i j * G.A c j) = G.w i - 2*G.x p i + 6*(G.A c i * G.x p i) := by
  have f (j : V) : G.E c j = 0 :=
    row0 (f := G.E c) (fun u _ => G.E_nonneg c u) w0 (mem_univ j)
  by_cases ne : i = c
  · subst i; simp [f,x0,w0]
  have u := G.commutator_eq p c i
  rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
    ite_eq_right (Ne.symm ne),x0,f] at u
  simp only [f,zero_mul,sub_zero] at u
  simp_rw [fun j => G.E_symm j i, mul_comm (G.A c _) (G.E i _)] at u
  have a := G.rowW c
  rw [x0,w0] at a
  have b := G.rowW i
  rcases low with e|e <;> rw [e] at u b ⊢ <;> linarith only [a,b,u]

theorem clean_incidence (two : ∀ i, G.x p i = -1 ∨ G.x p i = 0)
    (c : V) (x0 : G.x p c = 0) (w0 : G.w c = 0) :
    -2 * (∑ j, G.A c j * G.R p j) = (∑ i, -G.x p i * G.w i) + 9 + G.T p := by
  have step (i : V) (_ : i ∈ univ) :
      -2 * (∑ j, G.A c j * (G.E j i * G.x p i)) =
      -G.x p i * G.w i - 2 * G.x p i + 6 * (G.A c i * G.x p i) := by
    have e (j) : G.A c j * (G.E j i * G.x p i) = (G.E i j * G.A c j) * G.x p i := by
      rw [G.E_symm j i]; ring
    simp_rw [e,← sum_mul]
    have b := G.cleanBalance c x0 w0 i (two i)
    rcases two i with h|h <;> rw [h] at b ⊢ <;> linarith
  have q := sum_congr (s₁ := univ) rfl step
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at q
  rw [sum_comm] at q
  have r := G.rowW c
  rw [x0,w0] at r
  simp only [R]
  unfold S T at r
  unfold T
  simp only [← mul_sum] at q
  linarith only [q,r]

-- The weight of the deficit matrix induced on the lower degree class.
def borderedAdjacency : Matrix (Option V) (Option V) ℤ := Matrix.of G.B
def borderedDeficit : Matrix (Option V) (Option V) ℤ := Matrix.of G.K
-- The two omitted endpoints sharpen the entrywise commutator inequality.
private lemma pairSlack (i j : V) :
    2 * (∑ k, (G.A i k * G.E k j - G.E i k * G.A k j)) ≤
      2 * G.w j - 2*G.E i j := by
  have b (k : V) (_ : k ∈ univ) :
      G.A i k * G.E k j - G.E i k * G.A k j ≤
        G.E j k - (if i = k then G.E i j else 0) := by
    by_cases ne : i = k
    · subst k; simp [G.loopless,G.ed,G.E_symm]
    rw [ite_eq_right ne,G.E_symm j k]
    have := G.E_nonneg i k
    have := G.E_nonneg k j
    rcases G.zero_one i k with a|a <;> rcases G.zero_one k j with b|b <;> rw [a,b] <;> linarith
  have l := sum_le_sum b
  rw [sum_sub_distrib (f := G.E j),sum_ite_eq,ite_eq_left (mem_univ i)] at l
  unfold w
  linarith only [l]

private lemma smallTotal (three : G.T p = -3) (mx : ∀ i, G.x p i ≤ 0) (i : V) :
    G.w i ≤ 6 - G.x p i - G.x p i^2 := by
  have b (j : V) (_ : j ∈ univ) :
      G.x p j - (if i = j then G.x p i else 0) ≤ G.A i j * G.x p j := by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with u|u <;> simp [h,u,mx j]
  have r : G.T p - G.x p i ≤ G.S p i := by
    simpa [sum_sub_distrib,T,S] using sum_le_sum b
  linarith only [r,three,G.rowW i]

theorem three_excludes_second_offset (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (three : G.T p = -3) (i : V) : G.x p i ≠ -2 := by
  intro hi
  obtain ⟨range,_,_,_,_,sq⟩ := G.gap6_odd_reduction size
  have mx (j : V) := (range j).2
  have wi := G.smallTotal three mx i
  rw [hi] at wi
  have bound (j : V) : G.E i j ≤ 2 := by
    by_cases ne : j = i
    · subst j; simp [G.ed]
    have pair := two_terms (s := univ) (f := fun t => -G.x p t)
      (fun t _ => neg_nonneg.mpr (mx t)) (mem_univ j) (mem_univ i) ne
    rw [sum_neg_distrib,hi] at pair
    change -G.x p j + -(-2) ≤ -G.T p at pair
    have l : -1 ≤ G.x p j := by omega
    have u := mx j
    have c := G.pairSlack i j
    rw [G.commutator_eq p,G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,
      ite_eq_right (Ne.symm ne),hi] at c
    have wj := G.smallTotal three mx j
    have r := G.rowW i
    rw [hi] at r
    have s := G.rowW j
    rcases G.zero_one i j with a|a <;> rw [a] at c <;>
      interval_cases G.x p j <;> norm_num at wj c r s wi <;> omega
  have b := sum_le_sum (s := univ) fun j _ =>
    show G.E i j^2 ≤ 2*G.E i j by nlinarith [bound j,G.E_nonneg i j]
  rw [← mul_sum] at b
  change _ ≤ 2*G.w i at b
  have q := G.off i
  rw [hi] at q
  have h : 7 ≤ m := by omega
  linarith only [sq i hi,h,b,wi,q]

theorem three_two_degrees (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15)
    (three : G.T p = -3) (i : V) : G.x p i = -1 ∨ G.x p i = 0 := by
  have := G.three_excludes_second_offset (allOrders size) three i
  have := G.degree_floor_nonsquare size i
  have := (G.gap6_odd_reduction (allOrders size)).1 i
  omega

private def weight (i : V) := -G.x p i
private def countLow (i : V) := ∑ j, G.A i j * G.weight j
private def loss (i : V) := ∑ j, G.E i j * G.weight j
private def neighbours (f : V → ℤ) (i : V) := ∑ j, G.A i j * f j

structure TwoRows (G : BookGraph (4*m+13) m (m+6)) : Prop where
  two : ∀ i, G.x p i = -1 ∨ G.x p i = 0

namespace TwoRows
variable {G : BookGraph (4*m+13) m (m+6)} (C : TwoRows G)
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

omit C in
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

private lemma projection (j : V) (xj : G.weight j = 0)
    (w : ∑ i, G.weight i = 3) (a : ℤ)
    (v : ∀ i, G.weight i = 1 → G.countLow i = a) :
    G.neighbours G.loss j - (∑ k, G.E j k * G.countLow k) =
      (2+a-G.countLow j)*3 - 3*G.countLow j - G.loss j := by
  have e (i : V) (_ : i ∈ univ) :
      (∑ k, G.A j k * (G.E k i * G.weight i)) -
      (∑ k, G.E j k * (G.A k i * G.weight i)) =
      (2+a-G.countLow j)*G.weight i - 3*(G.A j i * G.weight i) - G.E j i * G.weight i := by
    rcases C.binary i with u|u
    · have e := TwoRows.cross (G := G) i j u xj
      rw [v i u] at e
      simp_rw [fun k => G.E_symm k j,fun k => G.symm k j] at e
      simp only [u,mul_one]
      simp_rw [fun k => G.E_symm k i,fun k => G.symm k i,mul_comm (G.A j _) (G.E i _),
        mul_comm (G.E j _) (G.A i _)]
      rw [G.symm j i,G.E_symm j i] at e
      linarith only [e]
    simp [u]
  have eq := sum_congr (s₁ := univ) rfl e
  simp only [sum_sub_distrib,← mul_sum,w] at eq
  rw [sum_comm (f := fun i k => G.A j k * (G.E k i * G.weight i)),
    sum_comm (f := fun i k => G.E j k * (G.A k i * G.weight i))] at eq
  simp only [← mul_sum] at eq
  exact eq

end TwoRows

-- When three vertices of smaller degree form a triangle, every other
-- vertex sees at most two of them. A second use of commutation gives a
-- divisibility obstruction for the deficit in that triangle.
theorem triangle_exclusion (hm : m = 9) (three : G.T p = -3)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (six : ∀ i, G.x p i = -1 → G.w i = 6) : False := by
  have size : Orders m := by unfold Orders; omega
  have C : TwoRows G := ⟨(G.two_degrees_of_positive_rows size floor).1⟩
  let f := fun i => G.w i - 2 - 4*G.weight i
  have sumY : ∑ i, G.weight i = 3 := by rw [TwoRows.wt,three]; decide
  have sumF : ∑ i, f i = 28 := by
    simp only [f,sum_sub_distrib,← mul_sum,sumY,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change G.W - _ - _ = _
    rw [C.total,three]
    omega
  have low (i : V) (x : G.weight i = 1) :
      G.w i = 6 ∧ G.countLow i = 2 ∧ f i = 0 := by
    have e := six i (by unfold weight at x; omega)
    unfold f
    exact ⟨e,by linarith only [e,x,three,(C.rows i).2.1],by omega⟩
  have pos (i : V) (_ : i ∈ univ) : 0 ≤ f i := by
    rcases C.binary i with u|u
    · rw [(low i u).2.2]
    have := floor i (by unfold weight at u; omega)
    have := G.evenW size i
    have := G.w_nonneg i
    unfold f
    omega
  have nf (i : V) : G.neighbours f i =
      G.neighbours G.w i - 2*G.deg i - 4*G.countLow i := by
    have b (j) : G.A i j * f j = G.A i j * G.w j - 2*G.A i j -
        4*(G.A i j*G.weight j) := by unfold f; ring
    simp only [neighbours,b,sum_sub_distrib,← mul_sum,deg,countLow]
  have yb (i : V) : G.countLow i ≤ 2 := by
    rcases C.binary i with u|u
    · exact (low i u).2.1.le
    have nn : 0 ≤ G.neighbours f i := sum_nonneg fun j hj => mul_nonneg (G.a0 i j) (pos j hj)
    obtain ⟨d,r,a⟩ := C.rows i
    rw [u] at d r a
    have b := (C.lossBounds i).1
    norm_num at d r a
    linarith only [nn,nf i,d,r,a,b,three,show (m:ℤ) = 9 by omega]
  have high (i : V) (nz : 0 < f i) : G.weight i = 0 ∧ G.countLow i = 2 := by
    have x := (C.binary i).resolve_left (fun u => nz.ne' (low i u).2.2)
    have := (C.rows i).2.1
    unfold f at nz
    have := yb i
    exact ⟨x,by omega⟩
  have missed (i : V) (x : G.weight i = 1) :
      G.neighbours f i = 28-2*G.loss i := by
    obtain ⟨d,_,a⟩ := C.rows i
    obtain ⟨w,z,_⟩ := low i x
    rw [x] at d a
    rw [w,z] at a
    linarith only [d,a,z,nf i,three,show (m:ℤ) = 9 by omega]
  have mass : (∑ i, G.weight i * G.loss i) = 14 := by
    have u (i : V) : G.weight i * G.neighbours f i =
        28*G.weight i-2*(G.weight i*G.loss i) := by
      rcases C.binary i with v|v
      · rw [missed i v,v]; ring
      rw [v]; ring
    have t (i : V) : f i * G.countLow i = 2*f i := by
      rcases (pos i (mem_univ _)).eq_or_lt with l|l
      · rw [← l]; ring
      rw [(high i l).2]; ring
    have b := TwoRows.symmetric (G := G) f
    simp only [u,t,sum_sub_distrib,← mul_sum,sumY,sumF] at b
    omega
  have ar (j : V) (hj : 0 < f j) : G.neighbours G.loss j ≤ 8 := by
    obtain ⟨xj,dj⟩ := high j hj
    have eq := C.projection j xj sumY 2 (fun i u => (low i u).2.1)
    have b := sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_left (yb k) (G.E_nonneg j k)
    rw [← sum_mul] at b
    change _ ≤ G.w j * 2 at b
    linarith only [b,eq,dj,(C.rows j).2.1,xj,three,(C.lossBounds j).1]
  have dvd (i : V) (_ : i ∈ univ) : 6 ∣ G.weight i * G.loss i := by
    rcases C.binary i with u|u
    · rw [u,one_mul]
      by_cases z : G.loss i = 0
      · simp [z]
      have l := C.lossBounds i
      obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt (show ∑ j, G.A i j*f j < ∑ j, f j by
        change G.neighbours f i < _
        rw [missed i u,sumF]
        omega)
      have a : G.A i j = 0 := by
        rcases G.zero_one i j with v|v
        · exact v
        simp [v] at hj
      rw [a,zero_mul] at hj
      have pt (k : V) (_ : k ∈ univ) : G.weight k * G.loss k ≤
          G.A j k * G.loss k + 6*G.weight k - 6*(G.A j k * G.weight k) +
          (if i = k then G.loss i - 6 else 0) := by
        by_cases ne : i = k
        · subst k; rw [ite_eq_left rfl,G.symm j i,a,u]; linarith
        rw [ite_eq_right ne]
        have v := C.lossBounds k
        rcases C.binary k with e|e
        · have := (low k e).1
          rcases G.zero_one j k with t|t <;> rw [e,t] <;> linarith
        rcases G.zero_one j k with t|t <;> rw [e,t] <;> linarith
      have b := sum_le_sum pt
      rw [mass,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        sumY,sum_ite_eq,ite_eq_left (mem_univ i)] at b
      change 14 ≤ G.neighbours G.loss j + 6*3 - 6*G.countLow j + (G.loss i - 6) at b
      have t : G.loss i = 6 := by have := (high j hj).2; have := ar j hj; have := (low i u).1; omega
      simp [t]
    simp [u]
  have z := Finset.dvd_sum dvd
  rw [mass] at z
  omega

-- For three independent low vertices the other rows have mass two
-- or six. The deficit preserves each of these classes.
private lemma independentPartition (size : Orders m) (three : G.T p = -3)
    (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (two : ∀ i, G.x p i = -1 → G.w i = 2) :
    (∀ i, G.w i = 2 ∨ G.w i = 6) ∧
    (∀ i, G.loss i = 2*G.weight i) ∧
    (∀ i, G.w i = 6 → ∀ j, G.w j = 2 → G.E i j = 0) := by
  have C : TwoRows G := ⟨(G.two_degrees_of_positive_rows size floor).1⟩
  have pos (i : V) : 2 ≤ G.w i := by
    rcases C.two i with u|u
    · exact (two i u).ge
    have := floor i u
    have := G.evenW size i
    have := G.w_nonneg i
    omega
  have low (i : V) (x : G.weight i = 1) : G.w i = 2 ∧ G.countLow i = 0 := by
    have w := two i (by unfold weight at x; omega)
    exact ⟨w,by linarith only [w,x,three,(C.rows i).2.1]⟩
  have closed (i : V) (x : G.weight i = 1) :
      G.loss i = 2 ∧ ∀ j, 2 < G.w j → G.A i j = 1 := by
    have pt (j : V) (_ : j ∈ univ) :
        2-2*G.A i j ≤ G.w j-G.A i j*G.w j := by
      rcases G.zero_one i j with u|u <;> rw [u] <;> linarith [pos j]
    have b := sum_le_sum pt
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at b
    change ↑(4*m+13)*2 - 2*G.deg i ≤ G.W - G.neighbours G.w i at b
    push_cast at b
    obtain ⟨w,d⟩ := low i x
    obtain ⟨di,_,a⟩ := C.rows i
    rw [x,w,d] at a
    have eq : G.loss i = 2 := by
      linarith only [b,C.total,w,d,a,three,di,x,(C.lossBounds i).2]
    refine ⟨eq,?_⟩
    intro j h
    have s : (∑ k, (G.w k-G.A i k*G.w k)) ≤ ∑ k, (2-2*G.A i k) := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      change G.W-G.neighbours G.w i ≤ ↑(4*m+13)*2 - 2*G.deg i
      push_cast
      linarith only [C.total,a,three,di,x,eq]
    have t := eqrow pt s (mem_univ j)
    rcases G.zero_one i j with u|u
    · rw [u] at t; linarith
    exact u
  have wt : ∑ i, G.weight i = 3 := by rw [TwoRows.wt,three]; decide
  have loss (i : V) : G.loss i = 2*G.weight i := by
    have p1 (j : V) (_ : j ∈ univ) : 2*G.weight j ≤ G.loss j := by
      rcases C.binary j with b|b
      · rw [b,(closed j b).1]; decide
      rw [b,mul_zero]; exact (C.lossBounds j).1
    have t : ∑ j, G.loss j ≤ ∑ j, 2*G.weight j := by
      unfold BookGraph.loss
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      simp_rw [fun i => G.E_symm i j,← sum_mul]
      change G.w j * G.weight j ≤ _
      rcases C.binary j with u|u <;> simp [u]
      exact (low j u).1.le
    exact (eqrow p1 t (mem_univ i)).symm
  have big (i : V) (h : 2 < G.w i) : G.weight i = 0 ∧ G.countLow i = 3 ∧ G.w i = 6 := by
    have z := (C.binary i).resolve_left (fun x => by have := (low i x).1; omega)
    have d : G.countLow i = 3 := by
      rw [← wt,countLow]
      apply sum_congr rfl
      intro j _
      rcases C.binary j with u|u
      · rw [G.symm,(closed j u).2 i h,one_mul]
      rw [u,mul_zero]
    exact ⟨z,d,by linarith only [z,d,three,(C.rows i).2.1]⟩
  have split (i : V) : G.w i = 2 ∨ G.w i = 6 := by
    rcases (pos i).eq_or_lt with l|l
    · exact .inl l.symm
    exact .inr (big i l).2.2
  refine ⟨split,loss,?_⟩
  intro j w
  obtain ⟨xj,dj,_⟩ := big j (by omega)
  have eq := C.projection j xj wt 0 (fun i u => (low i u).2)
  have n : G.neighbours G.loss j = 6 := by
    have b : G.neighbours G.loss j = 2*G.countLow j := by
      simp only [neighbours,loss,countLow,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    omega
  have bound (k : V) (_ : k ∈ univ) :
      G.E j k * G.countLow k ≤ G.E j k * 3 := by
    apply mul_le_mul_of_nonneg_left _ (G.E_nonneg j k)
    have := (C.rows k).2.1
    have := C.binary k
    have := split k
    omega
  have ev : (∑ k, G.E j k * 3) ≤ ∑ k, G.E j k * G.countLow k := by
    rw [← sum_mul]
    change G.w j * 3 ≤ _
    linarith only [loss j,xj,dj,w,n,eq]
  intro k wk
  have b := eqrow bound ev (mem_univ k)
  have l : G.countLow k ≤ 1 := by have := (C.rows k).2.1; have := C.binary k; omega
  nlinarith only [b,l,G.E_nonneg j k,mul_le_mul_of_nonneg_left l (G.E_nonneg j k)]

theorem three_low_partition (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (three : G.T p = -3) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0)
    (two : ∀ i, G.x p i = -1 → G.w i = 2) :
    (∀ i, G.w i = 2 ∨ G.w i = 6) ∧ (∀ i, G.R p i = 2*G.x p i) ∧
    (∀ i, G.w i = 6 → ∀ j, G.w j = 2 → G.E i j = 0) := by
  obtain ⟨a,b,c⟩ := G.independentPartition size three floor two
  refine ⟨a,?_,c⟩
  intro i
  have t := b i
  simp only [loss,weight,mul_neg,sum_neg_distrib] at t
  unfold R
  linarith

-- A vertex two degrees below the centre requires a large clean set
-- unless its deficit is concentrated on other vertices of low degree.
theorem second_offset_clean_count (size : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (lo : ∀ i, -2 ≤ G.x p i) (i : V) (x : G.x p i = -2) :
    vN - 3 + 2*G.Q p + 2*(G.U p i + G.S p i) + 4*G.R p i ≤
      4*((univ.filter fun j => G.x p j = 0 ∧ G.w j = 0).card : ℤ) := by
  have l := G.missedMass i (fun j _ => G.aboveThree size j (by have := lo j; omega))
  rw [G.dx,x] at l
  push_cast at l
  have a := G.aw i
  have w := G.rowW i
  rw [x] at a w
  change _ ≤ 4*G.sc
  linarith only [l,a,w,G.totalW]

-- With seven vertices of smaller degree the sum over a neighbourhood
-- leaves very little room for deficit on the other vertices.
theorem seven_low_rows (size : m = 9 ∨ m = 11 ∨ m = 13 ∨ m = 15)
    (t : G.T p = -7) (floor : ∀ i, G.x p i = 0 → G.w i ≠ 0) :
    (∀ i, G.x p i = 0 → G.w i = 2 ∨ (m = 15 ∧ G.w i = 4)) ∧
    (m = 9 → ∀ i, G.w i = 2-4*G.x p i ∧ G.R p i = 6*G.x p i) := by
  have ord : Orders m := .inr size
  have h := G.two_degrees_of_positive_rows ord floor
  have C : TwoRows G := ⟨h.1⟩
  have pt (j : V) (_ : j ∈ univ) : 2+4*G.weight j ≤ G.w j := by
    rcases C.two j with u|u
    · have := h.2.2.2 j u
      rw [weight,u]; omega
    have := floor j u
    have := G.evenW ord j
    have := G.w_nonneg j
    rw [weight,u]; omega
  have sy := TwoRows.wt (G := G)
  constructor
  · intro i x
    have z : G.weight i = 0 := by simp [weight,x]
    have b := sum_le_sum (s := univ) fun j a =>
      show 2*G.A i j + 4*(G.A i j * G.weight j) ≤ G.A i j*G.w j by
        linarith only [mul_le_mul_of_nonneg_left (pt j a) (G.a0 i j)]
    rw [sum_add_distrib,← mul_sum,← mul_sum] at b
    change 2*G.deg i + 4*G.countLow i ≤ G.neighbours G.w i at b
    obtain ⟨d,r,a⟩ := C.rows i
    rw [z] at d r a
    have l := pt i (mem_univ i)
    have e := G.evenW ord i
    have q := (C.lossBounds i).1
    norm_num at d r a
    omega
  intro m9 i
  have s : G.W ≤ ∑ j, (2+4*G.weight j) := by
    rw [C.total,sum_add_distrib,← mul_sum,sy,t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    omega
  have e (j) := (eqrow pt s (mem_univ j)).symm
  have eq : G.neighbours G.w i = 2*G.deg i+4*G.countLow i := by
    have k (j) : G.A i j * G.w j = 2*G.A i j + 4*(G.A i j*G.weight j) := by
      rw [e]; ring
    simp only [neighbours,k,sum_add_distrib,← mul_sum,deg,countLow]
  have r : G.loss i = -G.R p i := by simp [loss,weight,R]
  obtain ⟨d,c,a⟩ := C.rows i
  rw [e i,eq,r] at a
  constructor
  · rw [e,weight]; ring
  have z : (m:ℤ) = 9 := by omega
  rcases C.binary i with u|u <;> rw [u] at a <;> unfold weight at * <;>
    linarith only [a,c,d,u,e i,z,t]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
