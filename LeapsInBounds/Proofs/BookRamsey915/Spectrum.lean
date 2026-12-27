module
public import LeapsInBounds.Proofs.BookRamsey915.Clean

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
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma conjugate (s : ℝ) (S : ℤ) (hs : s^2 = S) (irr : Irrational s)
    (f : ℤ[X]) : (f.map (Int.castRingHom ℝ)).IsRoot s ↔
      (f.map (Int.castRingHom ℝ)).IsRoot (-s) := by
  have e : ∃ a b : ℤ, (f.map (Int.castRingHom ℝ)).eval s = a + b*s ∧
      (f.map (Int.castRingHom ℝ)).eval (-s) = a - b*s := by
    induction f using Polynomial.induction_on with
    | C a => exact ⟨a,0,by simp⟩
    | add f g hf hg =>
      obtain ⟨a,b,u,v⟩ := hf
      obtain ⟨c,d,w,z⟩ := hg
      refine ⟨a+c,b+d,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      push_cast; constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,b,u,v⟩ := ih
      refine ⟨b*S,a,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      push_cast; rw [← hs]; constructor <;> ring
  obtain ⟨a,b,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : (b:ℝ) = 0
  · simp [z]
  have ne (k : ℤ) : s ≠ (k:ℝ)/b := by simpa using irr.ne_rat ((k:ℚ)/b)
  constructor
  · intro h
    apply (ne (-a) ((eq_div_iff z).2 (by push_cast; linarith))).elim
  intro h
  exact (ne a ((eq_div_iff z).2 (by linarith))).elim

private lemma multiplicity (s : ℝ) (S : ℤ) (hs : s^2 = S) (irr : Irrational s)
    (f : ℤ[X]) : rootMultiplicity s (f.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-s) (f.map (Int.castRingHom ℝ)) := by
  by_cases z : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z,Polynomial.map_C,rootMultiplicity_C,rootMultiplicity_C]
  have e := conjugate s S hs irr f
  by_cases r : (f.map (Int.castRingHom ℝ)).IsRoot s
  · have a := e.mp r
    have d := multiplicity s S hs irr f.derivative
    rw [← derivative_map,derivative_rootMultiplicity_of_root r,
      derivative_rootMultiplicity_of_root a] at d
    by_cases q : f.map (Int.castRingHom ℝ) = 0
    · simp [q]
    have := (rootMultiplicity_pos q).mpr r
    have := (rootMultiplicity_pos q).mpr a
    omega
  rw [rootMultiplicity_eq_zero r,rootMultiplicity_eq_zero (mt e.mpr r)]
termination_by f.natDegree
decreasing_by exact natDegree_derivative_lt z

private lemma paired (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S)) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Even Z.card ∧ ∑ i ∈ Z, h.eigenvalues i = 0 := by
  let s := Real.sqrt S
  let l := h.eigenvalues
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast pos.le)
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  let P := univ.filter fun i => s = l i
  let N := univ.filter fun i => -s = l i
  have eq : P.card = N.card := by
    have e := multiplicity s S ss irr A.charpoly
    rw [← Matrix.charpoly_map,← count_roots,← count_roots,h.roots_charpoly_eq_eigenvalues,
      Multiset.count_map,Multiset.count_map] at e
    simpa [P,N,l,Finset.card,Finset.filter] using e
  have dis : Disjoint P N := by
    refine disjoint_left.mpr fun i a b => ?_
    have := (mem_filter.mp a).2
    have := (mem_filter.mp b).2
    linarith
  have split : (univ.filter fun i => l i ^ 2 = (S:ℝ)) = P ∪ N := by
    ext i
    simp only [P,N,mem_union,mem_filter,mem_univ,true_and,← ss]
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (a|a) <;> first | left; linarith | right; linarith
  change Even (univ.filter fun i => l i ^ 2 = (S:ℝ)).card ∧
    ∑ i ∈ univ.filter (fun i => l i ^ 2 = (S:ℝ)), l i = 0
  rw [split,card_union_of_disjoint dis,sum_union dis]
  have u : ∑ i ∈ P, l i = ∑ _ ∈ P, s := sum_congr rfl fun _ a => (mem_filter.mp a).2.symm
  have v : ∑ i ∈ N, l i = ∑ _ ∈ N, -s := sum_congr rfl fun _ a => (mem_filter.mp a).2.symm
  rw [u,v,sum_const,sum_const,eq]
  exact ⟨⟨_,rfl⟩,by simp⟩

private lemma diagonalize (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (D : Matrix ι ι ℝ) (u : ℝ) (nu : u ≠ 0)
    (sq : (A.map (Int.castRingHom ℝ)) * (A.map (Int.castRingHom ℝ)) =
      (S:ℝ) • (1 : Matrix ι ι ℝ) - u • D) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Z.card + D.rank = Fintype.card ι ∧
    ∑ i, h.eigenvalues i ^ 2 = ((A*A).trace : ℝ) := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let f := fun i => ((S:ℝ)-l i^2)/u
  have left : star U * U = 1 := Unitary.coe_star_mul_self _
  have right : U * star U = 1 := Unitary.coe_mul_star_self _
  have form : B = U * Matrix.diagonal l * star U := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using
      h.spectral_theorem
  have second : B*B = U * Matrix.diagonal (fun i => l i ^ 2) * star U := by
    rw [form,Matrix.mul_assoc,← Matrix.mul_assoc (star U),← Matrix.mul_assoc (star U),left,
      Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U,Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have mid : star U * D * U = Matrix.diagonal f := by
    have e : star U * (B*B) * U = Matrix.diagonal (fun i => l i ^ 2) := by
      rw [second,← Matrix.mul_assoc,← Matrix.mul_assoc,left,Matrix.one_mul,
        Matrix.mul_assoc,left,Matrix.mul_one]
    change B * B = _ at sq
    rw [sq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,left,
      Matrix.mul_smul,Matrix.smul_mul] at e
    ext i j
    have eq := congrArg (fun M => M i j) e
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      Matrix.diagonal_apply,f] at eq ⊢
    split_ifs at eq ⊢
    · apply (eq_div_iff nu).mpr; linarith
    exact (mul_eq_zero.mp (show u * (star U * D * U) i j = 0 by linarith)).resolve_left nu
  have rank : D.rank = (Matrix.diagonal f).rank := by
    have rev : D = U * Matrix.diagonal f * star U := by
      rw [← mid,← Matrix.mul_assoc,← Matrix.mul_assoc,right,Matrix.one_mul,Matrix.mul_assoc,right,
        Matrix.mul_one]
    apply le_antisymm
    · exact (congrArg Matrix.rank rev).le.trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    exact (congrArg Matrix.rank mid).symm.le.trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  constructor
  · rw [rank,Matrix.rank_diagonal,Fintype.card_subtype]
    have test (i) : f i ≠ 0 ↔ ¬ h.eigenvalues i ^ 2 = (S:ℝ) := by
      rw [show f i = ((S:ℝ)-l i^2)/u from rfl, ne_eq, div_eq_zero_iff, or_iff_left nu,
        sub_eq_zero,eq_comm]
    simp only [test,card_filter_add_card_filter_not,card_univ]
  have tr := congrArg Matrix.trace second
  rw [Matrix.trace_mul_cycle U, left,Matrix.one_mul,Matrix.trace_diagonal] at tr
  rw [← tr]
  unfold B
  rw [← Matrix.map_mul]
  simp [Matrix.trace]

lemma estimate (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S))
    (D : Matrix ι ι ℝ) (u : ℝ) (nu : u ≠ 0)
    (sq : (A.map (Int.castRingHom ℝ)) * (A.map (Int.castRingHom ℝ)) =
      (S:ℝ) • (1 : Matrix ι ι ℝ) - u • D) :
    let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
    Even Z.card ∧ Z.card + D.rank = Fintype.card ι ∧
    (∑ i ∈ Z, h.eigenvalues i) = 0 ∧
    A.trace^2 ≤ (D.rank:ℤ)*((A*A).trace - S*Z.card) := by
  let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (S:ℝ)
  obtain ⟨even,zero⟩ := paired A h S pos irr
  obtain ⟨rank,second⟩ := diagonalize A h S D u nu sq
  refine ⟨even,rank,zero,?_⟩
  have t : ∑ i, h.eigenvalues i = (A.trace : ℝ) := by
    simpa [Matrix.trace] using h.trace_eq_sum_eigenvalues.symm
  have tr : ∑ i ∈ Zᶜ, h.eigenvalues i = (A.trace : ℝ) := by
    rw [← sum_add_sum_compl Z] at t
    rw [zero,zero_add] at t
    exact t
  have zsq : (∑ i ∈ Z, h.eigenvalues i ^ 2) = ∑ _ ∈ Z, (S:ℝ) :=
    sum_congr rfl fun _ a => (mem_filter.mp a).2
  rw [← sum_add_sum_compl Z,zsq,sum_const,nsmul_eq_mul] at second
  have s : ∑ i ∈ Zᶜ, h.eigenvalues i ^ 2 = ((A*A).trace : ℝ) - (S:ℝ)*Z.card := by
    linarith only [second]
  have c : Zᶜ.card = D.rank := by rw [card_compl,← rank]; exact Nat.add_sub_cancel_left _ _
  have bound := sum_mul_sq_le_sq_mul_sq Zᶜ (fun _ => (1:ℝ)) h.eigenvalues
  simp only [one_mul,one_pow,tr,sum_const,nsmul_eq_mul,mul_one,c,s] at bound
  exact_mod_cast bound

-- Restrict the clean columns to the coordinates outside the clean set.
-- Their Gram matrix is S I minus the square of the clean principal block.
private lemma block (A : Matrix ι ι ℤ) (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (S : ℤ) (pos : 0 < S) (irr : Irrational (Real.sqrt S))
    (D : Matrix ι ι ℝ) (C : Finset ι)
    (comm : D * A.map (Int.castRingHom ℝ) = A.map (Int.castRingHom ℝ) * D)
    (zero : ∀ i, ∀ j ∈ C, D i j = 0)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then S else 0)
    (diag : ∀ i ∈ C, A i i = 4)
    (off : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → A i j ^ 2 = 1) :
    ∃ b : ℕ, Even b ∧ b ≤ C.card ∧ D.rank + 2*C.card ≤ Fintype.card ι + b ∧
      (4*(C.card:ℤ))^2 ≤ ((C.card:ℤ)-b)*(C.card*(C.card+15 : ℤ) - S*b) := by
  let B := A.map (Int.castRingHom ℝ)
  let L : Matrix C C ℤ := A.submatrix Subtype.val Subtype.val
  let R : Matrix ↥(Cᶜ) C ℝ := B.submatrix Subtype.val Subtype.val
  let F : Matrix ι ↥(Cᶜ) ℝ := D.submatrix id Subtype.val
  let J : Matrix ↥(Cᶜ) ι ℝ := Matrix.of fun i j => if i.val = j then 1 else 0
  have restrict (f : ι → ℝ) (hf : ∀ j ∈ C, f j = 0) : ∑ j : ↥(Cᶜ), f j = ∑ j, f j := by
    rw [← sum_subtype Cᶜ (fun _ => Iff.rfl) f,← sum_add_sum_compl C f,
      sum_eq_zero hf,zero_add]
  have fj : F * J = D := by
    ext i j
    simp only [F,J,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.of_apply,id_eq]
    rw [restrict (fun k => D i k * (if k = j then 1 else 0)) (fun k hk => by rw [zero i k hk,zero_mul])]
    simp
  have fr : F * R = 0 := by
    ext i j
    simp only [F,R,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,Matrix.zero_apply]
    rw [restrict (fun k => D i k * B k j) (fun k hk => by rw [zero i k hk,zero_mul])]
    change (D * B) i j = 0
    change D * B = B * D at comm
    rw [comm,Matrix.mul_apply]
    exact sum_eq_zero fun k _ => by rw [zero k _ j.property,mul_zero]
  have rank := Matrix.rank_add_rank_le_card_of_mul_eq_zero fr
  have small : D.rank ≤ F.rank := fj ▸ Matrix.rank_mul_le_left F J
  have sz : Fintype.card ↥(Cᶜ) + C.card = Fintype.card ι := by
    rw [Fintype.card_coe,card_compl,Nat.sub_add_cancel (card_le_univ C)]
  have l : (L.map (Int.castRingHom ℝ)).IsHermitian := h.submatrix Subtype.val
  have gram : L.map (Int.castRingHom ℝ) * L.map (Int.castRingHom ℝ) =
      (S:ℝ) • (1 : Matrix C C ℝ) - (1:ℝ) • (R.conjTranspose * R) := by
    ext i j
    have tot : (B*B) i j = if i = j then (S:ℝ) else 0 := by
      unfold B
      rw [← Matrix.map_mul,Matrix.map_apply,sq i i.property]
      simp
    rw [Matrix.mul_apply,← sum_add_sum_compl C,
      sum_subtype C (fun _ => Iff.rfl),sum_subtype Cᶜ (fun _ => Iff.rfl)] at tot
    have sy (k : ι) : B k i = B i k := by
      simpa only [Matrix.conjTranspose_apply,star_trivial] using congrArg (· i k) h.eq
    rw [one_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      mul_ite,mul_one,mul_zero,eq_sub_iff_add_eq]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,R,
      Matrix.submatrix_apply,sy]
    exact tot
  obtain ⟨ev,rk,_,cs⟩ := estimate L l S pos irr _ 1 one_ne_zero gram
  rw [Fintype.card_coe] at rk
  have smaller := Matrix.rank_mul_le_right R.conjTranspose R
  have tr : L.trace = 4*(C.card : ℤ) := by
    have v (i : C) : L i i = 4 := diag i i.property
    simp [Matrix.trace,v,mul_comm]
  have sym (i j : C) : L j i = L i j := by
    have v := congrArg (· i j) l.eq
    simpa [Matrix.conjTranspose_apply] using v
  have row (i j : C) : L i j * L j i = 1 + if i = j then 15 else 0 := by
    rw [sym i j,← pow_two]
    by_cases v : i = j
    · subst j; rw [show L i i = 4 from diag i i.property]; norm_num
    rw [ite_eq_right v,add_zero]
    exact off i i.property j j.property (fun e => v (Subtype.ext e))
  have second : (L*L).trace = (C.card:ℤ)*(C.card+15) := by
    simp [Matrix.trace,Matrix.mul_apply,row,sum_add_distrib]
  rw [tr,second] at cs
  refine ⟨_,ev,by omega,by omega,?_⟩
  rw [show (C.card:ℤ)-(↑(#{i | l.eigenvalues i ^ 2 = (S:ℝ)}) : ℤ) =
    ((R.conjTranspose * R).rank:ℤ) by omega]
  exact cs

end
end CleanSpectrum

lemma entries (i j : V) :
    G.borderedAdjacency (some i) (some j) =
      2*G.A i j-1 + (if i = j then 5+2*G.x p i else 0) ∧
    G.borderedDeficit (some i) (some j) =
      G.E i j - (if i = j then G.x p i^2+4*G.x p i else 0) := ⟨rfl,rfl⟩

lemma border_diag (i : V) :
    G.borderedAdjacency (some i) (some i) = 4+2*G.x p i ∧
    G.borderedDeficit (some i) (some i) = -(G.x p i^2+4*G.x p i) := by
  rw [(G.entries i i).1,(G.entries i i).2,G.loopless,show G.E i i = 0 by simp [E]]
  simp; ring

lemma border_symm (i j : Option V) :
    G.borderedAdjacency i j = G.borderedAdjacency j i ∧
    G.borderedDeficit i j = G.borderedDeficit j i := by
  cases i <;> cases j <;> try exact ⟨rfl,rfl⟩
  rename_i i j
  rw [(G.entries i j).1,(G.entries j i).1,(G.entries i j).2,(G.entries j i).2,
    G.symm,G.E_symm]
  by_cases e : i = j
  · subst j; exact ⟨rfl,rfl⟩
  simp [e,Ne.symm e]

lemma border_traces :
    G.borderedAdjacency.trace = 4*vN-2+2*G.T p ∧
    (G.borderedAdjacency * G.borderedAdjacency).trace =
      (vN+1)*(vN+16)-4*(3-G.Q p-4*G.T p) := by
  have b : G.borderedAdjacency none none = -2 := rfl
  have d : G.borderedDeficit none none = 3 := rfl
  simp only [Matrix.trace,Matrix.diag_apply,G.gap6_bordered_equations.1,ite_true,
    Fintype.sum_option,b,d,fun i => (G.border_diag i).1,fun i => (G.border_diag i).2,
    sum_sub_distrib,sum_add_distrib,← mul_sum,sum_neg_distrib,sum_const,card_univ,
    Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,T,Q]
  push_cast; constructor <;> ring

lemma irrational_size (size : m = 7 ∨ m = 9 ∨ m = 11) :
    Irrational (Real.sqrt (↑(vN+16) : ℝ)) := by
  rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
  rintro ⟨a,ha⟩
  rcases size with h|h|h <;> rw [h] at ha <;> norm_num at ha
  · rcases le_or_gt a (-8) with l|l <;> rcases le_or_gt a 7 with b|b <;> nlinarith
  all_goals rcases le_or_gt a (-9) with l|l <;> rcases le_or_gt a 8 with b|b <;> nlinarith

/-- The eigenvalues over the zero eigenspace of the bordered deficit
occur in opposite pairs. The remaining eigenvalues carry the full trace.
For any clean set the last inequality controls the loss of dimension
when its coordinate vectors and their images span overlapping spaces. -/
theorem gap6_kernel_trace (size : m = 7 ∨ m = 9 ∨ m = 11) :
    let B := G.borderedAdjacency.map (Int.castRingHom ℝ)
    let K := G.borderedDeficit.map (Int.castRingHom ℝ)
    let r := (K.rank : ℤ)
    ∃ h : B.IsHermitian,
      let Z := univ.filter fun i => h.eigenvalues i ^ 2 = (↑(vN+16) : ℝ)
      Even Z.card ∧ Z.card + K.rank = 4*m+14 ∧
      (∑ i ∈ Z, h.eigenvalues i) = 0 ∧
      (4*vN-2+2*G.T p)^2 ≤ r*((vN+16)*r - 4*(3-G.Q p-4*G.T p)) ∧
      ∀ C : Finset V, (∀ i ∈ C, G.x p i = 0 ∧ G.w i = 0) →
        ∃ b : ℕ, Even b ∧ b ≤ C.card ∧ K.rank + 2*C.card ≤ 4*m+14+b ∧
          (4*(C.card:ℤ))^2 ≤ ((C.card:ℤ)-b)*(C.card*(C.card+15 : ℤ) - (vN+16)*b) := by
  let A := G.borderedAdjacency
  let D := G.borderedDeficit
  let B := A.map (Int.castRingHom ℝ)
  let K := D.map (Int.castRingHom ℝ)
  have herm : B.IsHermitian := by
    ext i j
    simp [B,A,Matrix.conjTranspose_apply,(G.border_symm j i).1]
  have sq : B * B = (↑(vN+16) : ℝ) • (1 : Matrix (Option V) (Option V) ℝ) - (4:ℝ) • K := by
    unfold B
    rw [← Matrix.map_mul]
    ext i j
    simp only [A,Matrix.map_apply,G.gap6_bordered_equations.1,Int.coe_castRingHom,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,K,D]
    split <;> push_cast <;> ring
  have pos : 0 < vN+16 := by omega
  have irr := irrational_size size
  have order : Fintype.card (Option V) = 4*m+14 := by simp
  obtain ⟨ev,rk,zero,cs⟩ := CleanSpectrum.estimate A herm _ pos irr K 4 (by norm_num) sq
  rw [order] at rk
  refine ⟨herm,ev,rk,zero,?_,?_⟩
  · unfold A at cs
    rw [G.border_traces.1,G.border_traces.2] at cs
    have e : vN+1 = ((#{i | herm.eigenvalues i ^ 2 = (↑(vN+16) : ℝ)}) : ℤ) + K.rank := by omega
    rw [e] at cs
    exact cs.trans (le_of_eq (by ring))
  intro C hc
  let F := C.image some
  have card : F.card = C.card := card_image_of_injective C (Option.some_injective _)
  have z (i) (hi : i ∈ F) (j) : D i j = 0 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨x,w⟩ := hc a ha
    cases j with
    | none => change -G.x p a = 0; omega
    | some j =>
      have t := (sum_eq_zero_iff_of_nonneg (s := univ) (f := G.E a)
        (fun k _ => G.E_nonneg a k)).mp w j (mem_univ j)
      simp [D,(G.entries a j).2,t,x]
  have zk (i j) (hj : j ∈ F) : K i j = 0 := by
    have t : D i j = D j i := (G.border_symm i j).2
    simp [K,t,z j hj]
  have comm : K * B = B * K := by
    unfold B A K D
    rw [← Matrix.map_mul,← Matrix.map_mul,G.gap6_bordered_equations.2]
  have ss (i) (hi : i ∈ F) (j) : (A*A) i j = if i = j then vN+16 else 0 := by
    rw [show (A*A) i j = _ - 4*D i j from G.gap6_bordered_equations.1 i j,z i hi j]
    ring
  have diag (i) (hi : i ∈ F) : A i i = 4 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    simp [A,(G.border_diag a).1,(hc a ha).1]
  have off (i) (hi : i ∈ F) (j) (hj : j ∈ F) (ne : i ≠ j) : A i j ^ 2 = 1 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    have ab : a ≠ b := by simpa using ne
    rcases G.zero_one a b with h|h <;> norm_num [A,(G.entries a b).1,ab,h]
  have b := CleanSpectrum.block A herm _ pos irr K F comm zk ss diag off
  rw [card,order] at b
  exact b

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
