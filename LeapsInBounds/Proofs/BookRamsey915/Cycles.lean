module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.OddCycles
noncomputable section
open Polynomial
open scoped IntermediateField
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f (n+1) && upto f n

private lemma checked {f : ℕ → Bool} {n i : ℕ} (h : upto f n = true) (lo : 0 < i)
    (hi : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl|a
    · exact h.1
    exact ih h.2 (by omega)

-- The triple gives a prime, a primitive root and a quadratic nonresidue.
private def valid (s q : ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let (p,z,d) := v
  decide (2 < p ∧ p < 1600 ∧ 2*((p-1)/2) = p-1) &&
    upto (fun i => decide (i = 1 ∨ p ≤ i ∨ p % i ≠ 0)) 40 &&
    decide (z^q % p = 1) &&
    upto (fun i => decide (z^i % p ≠ 1)) (q-1) &&
    decide ((d+4*(z+z^(q-1))) % p = s % p) &&
    decide (d^((p-1)/2) % p ≠ 1 ∧ d^((p-1)/2) % p ≠ 0)

private lemma specialize {s q : ℕ} (hq : 0 < q) (v : ℕ × ℕ × ℕ)
    (ok : valid s q v = true) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (P : ℤ[X]) (e : (aeval z P)^2 + 4*(z+z⁻¹) = (s : ℂ)) : False := by
  obtain ⟨p,a,d⟩ := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hp,b,t⟩,pr⟩,u⟩,lt⟩,r⟩,n1,n0⟩ := ok
  have hp' : Nat.Prime p := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro i hi le
    have ub : i ≤ 40 := by
      have := Nat.le_sqrt.mp le
      nlinarith
    have ip : i < p := by have := Nat.le_sqrt.mp le; nlinarith
    have a1 := of_decide_eq_true (checked pr (by omega : 0 < i) ub)
    exact fun dvd => (by omega : p % i ≠ 0) (Nat.mod_eq_zero_of_dvd dvd)
  let : Fact p.Prime := ⟨hp'⟩
  have root : IsPrimitiveRoot (a : ZMod p) q := by
    apply IsPrimitiveRoot.mk_of_lt _ hq
    · rw [← Nat.cast_pow,← ZMod.natCast_mod, u,Nat.cast_one]
    intro i hi il ea
    have ne := of_decide_eq_true (checked lt hi (by omega))
    rw [← Nat.cast_pow,← Nat.cast_one, ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at ea
    exact ne ea
  let R : ℤ[X] := P^2 + 4*(X+X^(q-1)) - (s : ℤ[X])
  have inv : z^(q-1) = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,Nat.sub_add_cancel hq,hz.pow_eq_one]
  have zero : aeval z R = 0 := by simp [R,inv,map_ofNat,e]
  have dvd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hq) zero
  rw [← cyclotomic_eq_minpoly hz hq] at dvd
  have van : aeval (a : ZMod p) (cyclotomic q ℤ) = 0 := by
    simpa [aeval_def,eval₂_eq_eval_map,IsRoot.def] using root.isRoot_cyclotomic hq
  have ev : aeval (a : ZMod p) R = 0 := by
    obtain ⟨Q,hQ⟩ := dvd
    rw [hQ,map_mul,van,zero_mul]
  have res : (d : ZMod p)+4*((a : ZMod p)+(a : ZMod p)^(q-1)) = (s : ZMod p) := by
    exact_mod_cast (show ((↑(d+4*(a+a^(q-1))) : ZMod p)) = ↑s from
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr r)
  simp only [R,map_sub,map_add,map_pow,map_mul,map_ofNat,aeval_X,map_natCast] at ev
  have sq : (d : ZMod p) = (aeval (a : ZMod p) P)^2 := by linear_combination res - ev
  have f := ZMod.pow_card_sub_one (aeval (a : ZMod p) P)
  rw [← t,pow_mul,← sq,← Nat.cast_pow] at f
  split at f
  · rw [← Nat.cast_one (R := ZMod p),ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at f
    exact n1 f
  rw [← Nat.cast_zero,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.zero_mod] at f
  exact n0 f

private def residues57 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(0,0,0),(3,2,2),(7,2,5),(5,2,2),(11,4,7),
  (19,8,15),(29,24,14),(41,3,30),(19,4,2),(11,8,8),(23,4,17),
  (13,2,8),(53,24,5),(29,4,11),(31,9,24),(17,10,3),(103,61,24),
  (19,13,12),(191,52,84),(41,39,26),(43,25,5),(23,17,5),(47,14,41),
  (73,30,5),(101,16,18),(53,11,3),(109,97,69),(29,2,18),(59,4,40),
  (31,3,23),(311,260,194),(97,28,28),(67,16,43),(103,39,62),(71,58,11),
  (37,15,14),(149,63,58),(191,37,167),(79,9,3),(41,11,35),(83,16,55),
  (43,28,37),(173,83,171),(89,9,70),(181,14,130),(47,31,39),(283,163,188),
  (97,53,92),(197,59,58),(101,4,40),(103,25,31),(53,8,51),(107,16,73),
  (109,31,70),(331,67,115),(113,51,90),(229,183,32),(59,2,47),(709,149,327),
  (61,35,11),(367,47,314),(311,142,238),(127,9,77),(193,125,102),(131,4,40),
  (67,7,38),(269,16,60),(137,9,51),(139,4,40),(71,7,69),(569,302,507),
  (73,5,7),(293,16,66),(149,4,40),(151,36,131),(229,2,47),(463,380,350),
  (79,3,70),(317,16,72),(241,85,26),(163,84,78),(83,2,47),(167,25,37),
  (337,227,62),(1021,491,397),(173,64,28),(349,273,159),(89,3,14),(179,4,40),
  (181,4,40),(547,131,485),(277,125,60),(373,261,172),(283,27,148),(191,170,123),
  (97,21,19),(389,16,90),(197,39,108),(199,9,109),(101,8,75),(607,311,593),
  (103,51,67),(619,382,117),(313,61,285),(211,4,40),(107,8,78),(643,214,499),
  (109,96,59),(1091,353,691),(331,27,145),(223,9,194),(113,3,6),(227,16,163),
  (229,148,22),(461,16,108),(233,9,150)]

private def residues65 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(5,1,2),(5,4,3),(7,2,6),(17,13,14),(31,16,24),
  (7,3,5),(29,16,8),(17,15,7),(19,4,10),(31,29,13),(23,8,21),
  (37,8,14),(53,16,14),(29,4,19),(31,20,22),(17,3,12),(103,34,44),
  (0,0,0),(191,136,167),(41,36,12),(43,9,19),(23,10,20),(47,21,39),
  (73,52,31),(101,16,26),(53,4,48),(109,97,77),(29,2,26),(59,5,56),
  (31,17,15),(311,260,202),(97,77,87),(67,4,48),(103,39,70),(71,2,55),
  (37,2,18),(149,16,38),(191,37,175),(79,4,48),(41,6,13),(83,64,32),
  (43,28,2),(173,16,44),(89,42,41),(181,75,28),(47,40,13),(283,281,75),
  (97,94,46),(197,16,50),(101,4,48),(103,25,39),(53,2,2),(107,64,43),
  (109,36,42),(331,239,174),(113,63,21),(229,151,13),(59,2,55),(709,222,282),
  (61,2,55),(367,7,351),(311,142,246),(127,9,85),(193,164,68),(131,64,30),
  (67,61,45),(269,16,68),(137,2,55),(139,4,48),(71,59,66),(569,302,515),
  (73,5,15),(293,16,74),(149,4,48),(151,88,63),(229,216,223),(463,266,202),
  (79,3,78),(317,16,80),(241,102,35),(163,4,48),(83,2,55),(167,25,45),
  (337,227,70),(1021,125,782),(173,4,48),(349,256,28),(89,27,3),(179,64,111),
  (181,94,24),(547,131,493),(277,125,68),(373,256,329),(283,27,156),(191,170,131),
  (97,5,83),(389,16,98),(197,4,48),(199,193,156),(101,2,55),(607,122,582),
  (103,5,3),(619,400,192),(313,61,293),(211,4,48),(107,2,55),(643,96,190),
  (109,24,96),(1091,1024,789),(331,65,29),(223,94,97),(113,21,40),(227,29,215),
  (229,12,93),(461,16,116),(233,9,158)]

private def residues73 : List (ℕ × ℕ × ℕ) := [
  (0,0,0),(3,1,2),(0,0,0),(31,25,15),(5,2,3),(11,5,6),
  (7,3,6),(29,7,3),(17,9,12),(19,4,18),(11,2,8),(23,2,17),
  (13,2,11),(53,16,22),(29,4,27),(31,20,30),(17,3,3),(103,72,31),
  (19,14,14),(191,30,42),(41,21,22),(43,9,27),(23,5,20),(47,25,33),
  (73,52,39),(101,16,34),(53,4,3),(109,97,85),(29,8,26),(59,4,56),
  (31,17,23),(311,113,287),(97,46,7),(67,55,32),(103,39,78),(71,2,63),
  (37,32,5),(149,73,32),(191,166,28),(79,2,63),(41,29,12),(83,4,56),
  (43,12,39),(173,117,87),(89,9,86),(181,16,54),(47,13,46),(283,66,212),
  (97,48,83),(197,16,58),(101,49,48),(103,25,47),(53,8,14),(107,64,51),
  (109,36,50),(331,215,12),(113,9,24),(229,151,21),(59,8,11),(709,564,477),
  (61,2,2),(367,47,330),(311,206,185),(127,9,93),(193,87,20),(131,4,56),
  (67,2,63),(269,16,76),(137,9,67),(139,4,56),(71,7,14),(569,302,523),
  (73,45,60),(293,256,134),(149,4,56),(151,36,147),(229,216,2),(463,266,210),
  (79,3,7),(317,16,88),(241,102,43),(163,46,59),(83,8,82),(167,25,53),
  (337,255,212),(1021,125,790),(173,64,44),(349,16,96),(89,3,30),(179,16,143),
  (181,94,32),(547,267,310),(277,269,244),(373,16,102),(283,241,12),(191,170,139),
  (97,40,39),(389,35,333),(197,4,56),(199,193,164),(101,2,63),(607,308,189),
  (103,5,11),(619,382,133),(313,56,229),(211,16,167),(107,2,63),(643,611,603),
  (109,39,79),(1091,235,1055),(331,178,261),(223,177,5),(113,17,38),(227,4,56),
  (229,36,107),(461,16,124),(233,9,166)]


private def scan (s e : ℕ) (v : List (ℕ × ℕ × ℕ)) :=
  upto (fun q => q == e || valid s q (v[q]?.getD (0,0,0))) 116

private lemma residues (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73) :
    ∃ v, scan s (if s = 57 then 1 else if s = 65 then 18 else 2) v = true := by
  rcases size with rfl|rfl|rfl
  · exact ⟨residues57, by decide +kernel⟩
  · exact ⟨residues65, by decide +kernel⟩
  · exact ⟨residues73, by decide +kernel⟩

private def triple {R : Type} [Ring R] (x : R) := x^3 - 3*x

private def shift (s : ℕ) (u : ℝ) :=
  if s = 57 then u else if s = 65 then -triple (triple u) else -u

-- A square root in the cyclotomic field belongs to its ring of integers.
private lemma integralGen {q : ℕ} (hq : 0 < q) (z : ℂ) (hz : IsPrimitiveRoot z q)
    (y : ℂ) (hy : y ∈ ℚ⟮(z+z⁻¹)⟯) (iy : IsIntegral ℤ y) :
    y ∈ Algebra.adjoin ℤ ({z} : Set ℂ) := by
  let K := ℚ⟮z⟯
  let a := IntermediateField.AdjoinSimple.gen ℚ z
  have inc : ℚ⟮(z+z⁻¹)⟯ ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact Set.singleton_subset_iff.mpr (K.add_mem a.2 (K.inv_mem a.2))
  let b : K := ⟨y,inc hy⟩
  have ib : IsIntegral ℤ b := IsIntegral.tower_bot ((algebraMap K ℂ).injective) iy
  have : NeZero q := ⟨hq.ne'⟩
  have : IsCyclotomicExtension {q} ℚ K := by
    change IsCyclotomicExtension {q} ℚ (IntermediateField.adjoin ℚ {z}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      ((hz.isIntegral hq).tower_top (A := ℚ)).isAlgebraic]
    exact hz.adjoin_isCyclotomicExtension ℚ
  have ha : IsPrimitiveRoot a q := IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  obtain ⟨v,hv⟩ := (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton ha).isIntegral_iff.mp ib
  have f : b ∈ Algebra.adjoin ℤ ({a} : Set K) := hv ▸ v.2
  have g : (algebraMap K ℂ b) ∈ (Algebra.adjoin ℤ ({a} : Set K)).map
      (IsScalarTower.toAlgHom ℤ K ℂ) := ⟨b,f,rfl⟩
  rw [AlgHom.map_adjoin_singleton] at g
  exact g

private lemma exceptional {s q : ℕ} (size : s = 57 ∨ s = 65 ∨ s = 73)
    (hq : 0 < q) (le : q ≤ 116) {z : ℂ} (hz : IsPrimitiveRoot z q)
    (x u : ℝ) (e : (u : ℂ) = z+z⁻¹) (link : x^2 = (s : ℝ)-4*u) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ shift s u = 2 := by
  let D := ℚ⟮z+z⁻¹⟯
  let F := D.toSubfield.comap Complex.ofRealHom
  have sq : x^2 ∈ F := by
    change ((x^2 : ℝ) : ℂ) ∈ D
    rw [link]; push_cast; rw [e]
    exact D.sub_mem (D.natCast_mem s) (D.mul_mem (by norm_num)
      (IntermediateField.mem_adjoin_simple_self ℚ _))
  by_cases hx : x ∈ F
  · have eq : (x : ℂ)^2 = (s : ℂ) - 4*(z+z⁻¹) := by rw [← e]; exact_mod_cast link
    have ix : IsIntegral ℤ (x : ℂ) := IsIntegral.of_pow (n := 2) (by decide)
      (by rw [eq]; exact (isIntegral_natCast _).sub ((show IsIntegral ℤ (4 : ℂ) by exact_mod_cast (show IsIntegral ℤ ((4 : ℕ) : ℂ) from isIntegral_natCast _)).mul
        ((hz.isIntegral hq).add (hz.inv.isIntegral hq))))
    have mem := integralGen hq z hz (x : ℂ) hx ix
    rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
    obtain ⟨P,hP⟩ := mem
    change aeval z P = (x : ℂ) at hP
    obtain ⟨v,hv⟩ := residues s size
    have ok := checked hv hq le
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with r|r
    · right
      rcases size with rfl|rfl|rfl <;> norm_num [shift] at r ⊢ <;> subst q
      · have a := hz.pow_eq_one
        rw [pow_one] at a
        have b : (u : ℂ) = 2 := by rw [e,a]; norm_num
        exact_mod_cast b
      · have a : z^9 = -1 := (sq_eq_one_iff.mp
          (show (z^9)^2 = 1 by rw [← pow_mul]; exact hz.pow_eq_one)).resolve_left
            (fun h => (by decide : ¬18 ∣ 9) (hz.dvd_of_pow_eq_one _ h))
        have t (w : ℂ) (hw : w ≠ 0) : triple (w+w⁻¹) = w^3+(w^3)⁻¹ := by
          unfold triple; field_simp; ring
        have b : triple (triple (u : ℂ)) = -2 := by
          rw [e,t z (hz.ne_zero (by decide)),t _ (pow_ne_zero 3 (hz.ne_zero (by decide))),
            ← pow_mul,show 3*3 = 9 by decide,a]; norm_num
        unfold triple at b ⊢
        have a2 : triple (triple u) = -2 := by unfold triple; exact_mod_cast b
        unfold triple at a2
        linarith
      have a : z = -1 := (sq_eq_one_iff.mp hz.pow_eq_one).resolve_left
        (fun h => (by decide : ¬2 ∣ 1) (hz.dvd_of_pow_eq_one _ (by rw [pow_one,h])))
      have b : (u : ℂ) = -2 := by rw [e,a]; norm_num
      have a2 : u = -2 := by exact_mod_cast b
      linarith
    exact (specialize hq _ r hz P (by rw [hP,eq]; ring)).elim
  exact Or.inl ⟨F,sq,hx⟩

section Multiplicity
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma rowTwo (f : ι → ℤ) (nn : ∀ i, 0 ≤ f i) (tot : ∑ i, f i = 2) :
    ∃ a b, ∀ j, f j = (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  let g := fun j => f j - (if a = j then 1 else 0)
  have gn (j) : 0 ≤ g j := by
    unfold g
    have := nn j
    split <;> subst_vars <;> omega
  have gt : ∑ j, g j = 1 := by simp [g,sum_sub_distrib,tot]
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, g j ≠ 0 by omega)
  have r (j) : 0 ≤ g j - (if b = j then 1 else 0) := by
    have := gn j
    split <;> subst_vars <;> omega
  have h := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => r j)).mp
    (by simp [sum_sub_distrib,gt])
  exact ⟨a,b,fun j => by have e := h j (mem_univ j); unfold g at e; omega⟩

private lemma reciprocal {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (t : F) :
    ∃ z w : F, z+w = t ∧ z*w = 1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < 2)
  exact ⟨(t+r)/2,(t-r)/2,by ring,by linear_combination -hr/4⟩

-- Traversing either of the two incidences multiplies the corresponding
-- complex amplitude by z. There are at most twice as many amplitudes as vertices.
private lemma orderBound (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 58) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ (116) ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ (116) ∧ z^d = 1 by
    obtain ⟨d,hd,le,e⟩ := this
    have u := orderOf_dvd_of_pow_eq_one e
    exact ⟨orderOf z,Nat.pos_of_dvd_of_pos u hd,(Nat.le_of_dvd hd u).trans le,IsPrimitiveRoot.orderOf z⟩
  by_cases z2 : z^2 = 1
  · exact ⟨2,by decide,by have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨nz.choose⟩); omega,z2⟩
  choose a b ab using fun i => rowTwo (K i) (nn i) (row i)
  have edge (i j) : 0 < K i j ↔ a i = j ∨ b i = j := by
    by_cases h : a i = j <;> by_cases k : b i = j <;> norm_num [ab,h,k]
  have val (i) : v (a i)+v (b i) = (z+z⁻¹)*v i := by
    have h := vec i
    simpa [ab,add_mul,ite_mul,sum_add_distrib] using h
  let f := fun i j => z*v i-v j
  let D := (univ.image fun i => f i (a i)) ∪ (univ.image fun i => f i (b i))
  have mem (i j) (e : 0 < K i j) : f i j ∈ D := by
    rcases (edge i j).mp e with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have step (i j r) (e : v j + v r = (z+z⁻¹)*v i) (hr : 0 < K i r) :
      z * f i j ∈ D := by
    have t : z*f i j = f r i := by
      unfold f
      linear_combination -z*e - v i*mul_inv_cancel₀ hz
    rw [t]
    exact mem r i (by rw [ks]; exact hr)
  have closed (x) (hx : x ∈ D) : z*x ∈ D := by
    rcases mem_union.mp hx with e|e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact step i (a i) (b i) (val i) ((edge _ _).mpr (Or.inr rfl))
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact step i (b i) (a i) ((add_comm _ _).trans (val i)) ((edge _ _).mpr (Or.inl rfl))
  obtain ⟨i,hi⟩ := nz
  have pos := (edge i (a i)).mpr (Or.inl rfl)
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ D, x ≠ 0 := by
    by_cases h : f i (a i) = 0
    · refine ⟨_,mem (a i) i (by rw [ks]; exact pos),?_⟩
      intro e
      unfold f at h e
      exact mul_ne_zero (sub_ne_zero.mpr z2) hi (by linear_combination z*h + e)
    exact ⟨_,mem i (a i) pos,h⟩
  have reach (n : ℕ) : z^n*x ∈ D := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact closed _ ih
  have card : D.card < (range (116+1)).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range (116+1)) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ (116) ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

omit [DecidableEq ι] in
private lemma weightedSum (l : ι → ℝ) (w : ℝ → ℝ)
    (rule : ∀ j, #{i | l j = l i} = #{i | -l j = l i} ∨ w (l j ^ 2) = 0) :
    ∑ i, w (l i ^ 2)*l i = 0 := by
  let f (x : ℝ) := w (x ^ 2)*x
  have fiber (u : ℝ) (hu : u ∈ univ.image fun i => l i ^ 2) :
      ∑ i ∈ univ.filter (fun i => l i^2 = u), f (l i) = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    by_cases nz : l j = 0
    · rw [nz]
      apply sum_eq_zero
      intro i hi
      have e := (mem_filter.mp hi).2
      have z : l i = 0 := by nlinarith
      simp [f,z]
    have neg : f (-l j) = -f (l j) := by simp [f]
    have eq (i) : (if l i^2 = l j^2 then f (l i) else 0) =
        (if l j = l i then f (l j) else 0) - (if -l j = l i then f (l j) else 0) := by
      by_cases a : l j = l i
      · rw [← a]; simp [show -l j ≠ l j by intro e; apply nz; linarith]
      by_cases b : -l j = l i
      · rw [← b]; simp [neg,show l j ≠ -l j by intro e; apply nz; linarith]
      have r : l i^2 ≠ l j^2 := by
        intro e
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with r|r
        · exact a r
        exact b (by linarith)
      simp [r,a,b]
    rw [sum_filter]
    simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    rcases rule j with cnt|e
    · rw [cnt,sub_self]
    have z : f (l j) = 0 := by unfold f; rw [e]; ring
    rw [z]; ring
  have e := sum_eq_zero fiber
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun j => l j^2) hi)] at e
  exact e

private def stepValue (x : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => x*stepValue x (n+1)-stepValue x n

variable {α : Type} [Fintype α] [DecidableEq α]

-- Extend paths in both directions. The choice of endpoints is independent
-- of the column of the orthogonal matrix.
omit [Fintype ι] [DecidableEq ι] in
private lemma walks (K : α → α → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (U : α → ι → ℝ) (u : ι → ℝ)
    (vec : ∀ i j, ∑ r, (K i r : ℝ)*U r j = u j*U i j) (i : α) :
    (∃ a b, a ≠ i ∧ b ≠ i ∧ ∀ j, u j * U i j = U a j + U b j) ∧
    ∃ a b, ∀ j, triple (triple (u j)) * U i j = U a j + U b j := by
  choose a b ab using fun i => rowTwo (K i) (nn i) (row i)
  have edges (x y) : 0 < K x y ↔ a x = y ∨ b x = y := by
    by_cases h : a x = y <;> by_cases k : b x = y <;> norm_num [ab,h,k]
  have val (x j) : u j*U x j = U (a x) j + U (b x) j := by
    simpa [ab,add_mul,ite_mul,sum_add_distrib] using (vec x j).symm
  have next (x y) (h : 0 < K x y) :
      ∃ z, 0 < K y z ∧ ∀ j, u j * U y j = U x j + U z j := by
    rw [ks] at h
    rcases (edges y x).mp h with rfl|rfl
    · exact ⟨_,(edges _ _).mpr (.inr rfl),val _⟩
    exact ⟨_,(edges _ _).mpr (.inl rfl),fun j => (val y j).trans (add_comm _ _)⟩
  have ne := mt (edges i i).mpr (by rw [diag]; omega)
  refine ⟨⟨a i,b i,fun e => ne (.inl e),fun e => ne (.inr e),val _⟩,?_⟩
  have walk (n : ℕ) : ∃ x y z w, 0 < K x z ∧ 0 < K y w ∧
      (∀ j, stepValue (u j) n * U i j = U x j + U y j) ∧
      (∀ j, stepValue (u j) (n+1) * U i j = U z j + U w j) := by
    induction n with
    | zero =>
      exact ⟨i,i,a i,b i,(edges _ _).mpr (.inl rfl),(edges _ _).mpr (.inr rfl),
        fun j => by rw [stepValue,two_mul],fun j => by rw [stepValue,val]⟩
    | succ n ih =>
      obtain ⟨x,y,z,w,xz,yw,r,t⟩ := ih
      obtain ⟨p,hp,e⟩ := next x z xz
      obtain ⟨q,hq,f⟩ := next y w yw
      refine ⟨z,w,p,q,hp,hq,t,fun j => ?_⟩
      rw [stepValue,sub_mul,mul_assoc,t,r,mul_add,e,f]
      ring
  obtain ⟨_,_,c,d,_,_,_,t⟩ := walk 8
  have nine (x : ℝ) : triple (triple x) = stepValue x 9 := by
    simp only [triple,stepValue]; ring
  exact ⟨c,d,fun j => by rw [nine]; exact t j⟩

omit [DecidableEq α] in
private lemma step_bound (U : α → ℝ) (u : ℝ) (nz : ∃ i, U i ≠ 0)
    (eq : ∀ i, ∃ a b, u*U i = U a+U b) : |u| ≤ 2 := by
  obtain ⟨j,hj⟩ := nz
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |U i|) ⟨j,mem_univ j⟩
  have pos := (abs_pos.mpr hj).trans_le (hi j (mem_univ j))
  obtain ⟨a,b,e⟩ := eq i
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul,e,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hi a (mem_univ a)) (hi b (mem_univ b)))

private lemma modes (K : α → α → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card α ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (x u : ℝ) (link : x^2 = (s : ℝ) - 4*u)
    (v : α → ℝ) (nz : ∃ i, v i ≠ 0) (vec : ∀ i, ∑ j, (K i j : ℝ)*v j = u*v i) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ shift s u = 2 := by
  obtain ⟨z,w,e,t⟩ := reciprocal (u : ℂ)
  have ne := left_ne_zero_of_mul_eq_one t
  rw [show w = z⁻¹ from eq_inv_of_mul_eq_one_right t] at e
  have vc (i) : ∑ j, (K i j : ℂ)*(v j : ℂ) = (z+z⁻¹)*(v i : ℂ) := by
    rw [e]; exact_mod_cast vec i
  obtain ⟨a,ha⟩ := nz
  obtain ⟨q,hq,le,hz⟩ := orderBound K ks nn row bound (fun i => v i) ⟨a,by exact_mod_cast ha⟩ z ne vc
  exact exceptional size hq le hz x u e.symm link

-- A symmetric contraction whose trace pairing with the original matrix
-- preserves its trace. On the cycle block it averages two signed steps.
private lemma contraction (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (C : Finset ι) (K : C → C → ℤ)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (bound : C.card ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (sq : ∀ (i : C) j, (A*A) i j = (if i.val = j then (s : ℤ) else 0) -
      4*(∑ a : C, if a.val = j then K i a else 0)) :
    ∃ P : ι → ι → ℝ, (∀ i j, P i j = P j i) ∧ (∀ i, ∑ j, P i j ^ 2 ≤ 1) ∧
      (∑ i, ∑ j, P i j * A i j) = (A.trace : ℝ) ∧
      ∀ i : C, ∃ a b : C,
        (a ≠ i ∧ b ≠ i ∧ ∀ j, 2 * P i j =
          (if a.val = j then 1 else 0) + (if b.val = j then 1 else 0)) ∨
        (∀ j, 2 * P i j =
          -((if a.val = j then 1 else 0) + (if b.val = j then 1 else 0))) := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let k := fun j => ((s : ℝ)-l j^2)/4
  let V := fun (i : C) j => U i j
  have col (i j) : ∑ r, U r i*U r j = if i = j then 1 else 0 := by
    have e : star U * U = 1 := Unitary.coe_star_mul_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have ort (i j) : ∑ r, U i r*U j r = if i = j then 1 else 0 := by
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (h.mulVec_eigenvectorBasis j) i
    rw [mul_comm (U i j)]
    simpa [B,U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct] using e
  have ku (i : C) (j) : ∑ a, (K i a : ℝ)*V a j = k j * V i j := by
    have e : ((B*B)*U) i j = U i j * l j ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i j * l j = _
      rw [bu]; ring
    rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm, Matrix.mul_apply] at e
    simp only [Matrix.map_apply,sq,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_sum,Int.cast_ite,Int.cast_zero,sub_mul,ite_mul,zero_mul,
      sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,mul_assoc,← mul_sum] at e
    simp only [sum_mul,ite_mul,zero_mul] at e
    rw [sum_comm] at e
    simp only [sum_ite_eq,mem_univ,ite_true] at e
    unfold V k
    linarith only [e]
  have step := walks K ks nn row diag V k ku
  let seen := fun t : ℝ => ∃ j, l j ^ 2 = t ∧ ∃ i : C, V i j ≠ 0
  let w := fun t => if seen t then shift s (((s : ℝ)-t)/4)/2 else 1
  have small (j) : |w (l j^2)| ≤ 1 := by
    by_cases v : seen (l j^2)
    · obtain ⟨r,e,nz⟩ := v
      rw [← e]
      have a : |k r| ≤ 2 := step_bound (fun i => V i r) _ nz fun i => by
        obtain ⟨a,b,_,_,t⟩ := (step i).1
        exact ⟨a,b,t r⟩
      have b : |triple (triple (k r))| ≤ 2 := step_bound (fun i => V i r) _ nz fun i => by
        obtain ⟨a,b,t⟩ := (step i).2
        exact ⟨a,b,t r⟩
      unfold w
      rw [ite_eq_left (show seen (l r^2) from ⟨r,rfl,nz⟩),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
        div_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul]
      change |shift s (k r)| ≤ 2
      unfold shift; split_ifs <;> simp_all only [abs_neg]
    simp [w,v]
  have pair (j) : #{i | l j = l i} = #{i | -l j = l i} ∨ w (l j^2)-1 = 0 := by
    by_cases v : seen (l j^2)
    · obtain ⟨r,e,nz⟩ := v
      have eq : k r = k j := by simp [k,e]
      rcases modes K ks nn row (by simpa using bound) s size (l j) (k r)
          (by rw [eq]; unfold k; ring) (fun i => V i r) nz (fun i => ku i r) with ⟨F,u,z⟩|u
      · exact .inl (pairedCount A h F _ u z)
      right
      rw [eq] at u
      rw [show w (l j^2) = shift s (k j)/2 by
        unfold w; rw [ite_eq_left (show seen (l j^2) from ⟨r,e,nz⟩)],u]
      norm_num
    right; simp [w,v]
  let P := fun i j => ∑ r, U i r * w (l r^2) * U j r
  refine ⟨P,fun i j => sum_congr rfl fun r _ => by ring,?_,?_,?_⟩
  · intro i
    have parseval (v : ι → ℝ) : ∑ j, (∑ r, v r * U j r)^2 = ∑ r, v r^2 := by
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      simp only [mul_mul_mul_comm (v r) (U _ r),← mul_sum,col]
      simp
    rw [show ∑ j, P i j ^ 2 = ∑ r, (U i r * w (l r^2))^2 from
      parseval (fun r => U i r * w (l r^2))]
    calc
      _ ≤ ∑ r, U i r * U i r := sum_le_sum fun r _ => by
        rw [mul_pow,← pow_two]
        exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (small r))
      _ = 1 := by simp [ort]
  · have eq (i) : ∑ j, P i j * A i j = ∑ r, w (l r^2)*l r*(U i r*U i r) := by
      simp only [P,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      have t (j) : U i r * w (l r^2) * U j r * A i j =
          U i r * w (l r^2) * (B i j * U j r) := by simp [B]; ring
      simp only [t,← mul_sum]
      change U i r * w (l r^2) * (B*U) i r = _
      rw [bu]; ring
    simp only [eq]
    rw [sum_comm]
    simp only [← mul_sum,col,ite_true,mul_one]
    have a := weightedSum l (fun t => w t-1) pair
    simp only [sub_mul,one_mul,sum_sub_distrib] at a
    rw [sub_eq_zero.mp a]
    simpa [Matrix.trace,l] using h.trace_eq_sum_eigenvalues.symm
  intro i
  have t (r) : 2 * (U i r * w (l r^2)) = shift s (k r)*V i r := by
    by_cases v : V i r = 0
    · change U i r = 0 at v
      simp [V,v]
    unfold w
    rw [ite_eq_left (show seen (l r^2) from ⟨r,rfl,i,v⟩)]
    unfold V k; ring
  have form (j) : 2 * P i j = ∑ r, shift s (k r)*V i r * U j r := by
    simp only [P,mul_sum,← mul_assoc,t]
  obtain ⟨a,b,na,nb,e⟩ := (step i).1
  by_cases a57 : s = 57
  · refine ⟨a,b,.inl ⟨na,nb,fun j => ?_⟩⟩
    rw [form]
    simp only [shift,a57,ite_true,e,add_mul,sum_add_distrib,V,ort]
  by_cases a65 : s = 65
  · obtain ⟨c,d,t9⟩ := (step i).2
    refine ⟨c,d,.inr fun j => ?_⟩
    rw [form]
    simp only [shift,ite_eq_right a57,ite_eq_left a65,neg_mul,t9,add_mul,sum_add_distrib,V,ort,sum_neg_distrib]
  refine ⟨a,b,.inr fun j => ?_⟩
  rw [form]
  simp only [shift,a57,a65,ite_false,neg_mul,e,add_mul,sum_add_distrib,V,ort,sum_neg_distrib]

/-- A closed block of c cycle rows contributes at most c after averaging.
Cauchy–Schwarz bounds the remaining r rows by r times the square root of r+15. -/
theorem cycle_trace (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (entry : ∀ i j, if i = j then -2 ≤ A i j ∧ A i j ≤ 4 else A i j = -1 ∨ A i j = 1)
    (C : Finset ι) (K : C → C → ℤ) (dc : ∀ i ∈ C, 0 ≤ A i i)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (row : ∀ i, ∑ j, K i j = 2) (diag : ∀ i, K i i = 0)
    (bound : C.card ≤ 58) (s : ℕ) (size : s = 57 ∨ s = 65 ∨ s = 73)
    (sq : ∀ (i : C) j, (A*A) i j = (if i.val = j then (s : ℤ) else 0) -
      4*(∑ a : C, if a.val = j then K i a else 0)) :
    A.trace ≤ (C.card : ℤ) ∨ (A.trace - C.card)^2 ≤
      ((Cᶜ.card : ℤ))^2*(Cᶜ.card + 15 : ℤ) := by
  obtain ⟨P,ps,norm,tr,pt⟩ := contraction A h C K ks nn row diag bound s size sq
  let f := fun i => ∑ j, P i j * A i j
  have low (i) (hi : i ∈ C) (j) : -1 ≤ (A i j : ℝ) := by
    have e := entry i j
    split at e
    · subst j; exact_mod_cast (show -1 ≤ A i i by have := dc i hi; omega)
    exact_mod_cast (show -1 ≤ A i j by omega)
  have short (i) (hi : i ∈ C) : f i ≤ 1 := by
    obtain ⟨a,b,t⟩ := pt ⟨i,hi⟩
    have up (j : C) (ne : j ≠ ⟨i,hi⟩) : (A i j : ℝ) ≤ 1 := by
      have e := entry i j
      rw [ite_eq_right (show i ≠ j.val from fun h => ne (Subtype.ext h.symm))] at e
      exact_mod_cast (show A i j ≤ 1 by omega)
    have eq (d : ℝ) (e : ∀ j, 2 * P i j =
        d*((if a.val = j then 1 else 0)+(if b.val = j then 1 else 0))) :
        2*f i = d*((A i a : ℝ)+A i b) := by
      simp only [f,mul_sum,← mul_assoc,e]
      simp only [mul_assoc,add_mul,ite_mul,one_mul,zero_mul,← mul_sum,
        sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
    rcases t with ⟨na,nb,t⟩|t
    · linarith only [eq 1 (by simpa using t),up a na,up b nb]
    linarith only [eq (-1) (by simpa using t),low i hi a,low i hi b]
  have zero (i) (hi : i ∈ Cᶜ) (j) (hj : j ∉ Cᶜ) : P i j * A i j = 0 := by
    obtain ⟨a,b,t⟩ := pt ⟨j,by simpa using hj⟩
    have ne (x : C) : x.val ≠ i := fun e => (mem_compl.mp hi) (e ▸ x.property)
    rw [ps]
    have z : 2 * P j i = 0 := by
      rcases t with ⟨_,_,t⟩|t <;> simpa [ne a,ne b] using t i
    rw [show P j i = 0 by linarith,zero_mul]
  have long (i) (hi : i ∈ Cᶜ) : f i ≤ Real.sqrt (Cᶜ.card+15) := by
    have ub : ∑ j ∈ Cᶜ, (A i j : ℝ)^2 ≤ (Cᶜ.card : ℝ)+15 := by
      have pt (j) (_ : j ∈ Cᶜ) : (A i j : ℝ)^2 ≤ 1 + if i = j then 15 else 0 := by
        have e := entry i j
        split_ifs at *
        · obtain ⟨a,b⟩ := e
          have a' : -2 ≤ (A i j : ℝ) := by exact_mod_cast a
          have b' : (A i j : ℝ) ≤ 4 := by exact_mod_cast b
          nlinarith
        rcases e with e|e <;> norm_num [e]
      simpa [sum_add_distrib,hi] using sum_le_sum pt
    have pv : ∑ j ∈ Cᶜ, P i j ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)).trans (norm i)
    unfold f
    rw [← sum_subset (subset_univ Cᶜ) (fun j _ hj => zero i hi j hj)]
    exact Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) pv).trans ub))
  have a := sum_le_sum short
  have b := sum_le_sum long
  rw [sum_const,nsmul_eq_mul,mul_one] at a
  rw [sum_const,nsmul_eq_mul] at b
  have t := sum_add_sum_compl C f
  change (∑ i, f i) = _ at tr
  by_cases le : A.trace ≤ (C.card : ℤ)
  · exact .inl le
  right
  have pos : 0 ≤ (A.trace : ℝ)-C.card := sub_nonneg.mpr (by exact_mod_cast (le_of_not_ge le))
  have e : (A.trace : ℝ)-C.card ≤ Cᶜ.card * Real.sqrt (Cᶜ.card+15) := by linarith
  have w := pow_le_pow_left₀ pos e 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at w
  exact_mod_cast w

end
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.OddCycles
