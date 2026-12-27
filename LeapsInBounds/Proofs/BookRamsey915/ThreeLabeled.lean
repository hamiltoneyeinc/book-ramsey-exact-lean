module
public import LeapsInBounds.Proofs.BookRamsey915.ThreeGeneral
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link0
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link1
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link2
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link3
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link4
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link5
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link6
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link7
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link8
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link9
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link10
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link11
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link12
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link13
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link14
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link15
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link16
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link17
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link18
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link19
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link20
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link21
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link22
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link23
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link24
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link25
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link26
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link27
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link28
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link29
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link30
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link31
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link32
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link33
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link34
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link35
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link36
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link37
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link38
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link39
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link40
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link41
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link42
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link43
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link44
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Link45

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 3200000
local notation "V" => Fin (4 * 9 + 13)
variable {G : BookGraph (4 * 9 + 13) 9 (9 + 6)} {s : Shape} {d : ℤ}

namespace Label
variable (L : Label G s)

lemma radLayer {i : V} (h : i ∈ normals G) {r : ℤ} (e : radius G i = r) :
    i ∈ layer G r := mem_filter.mpr ⟨mem_univ _,by rw [tagRad i h,e]⟩

lemma capRad {i : V} (h : i ∈ normals G) (j : V) : G.E i j ≤ radius G i := by
  have a := capPair G i j
  rw [tagRad i h] at a
  exact a.trans (min_le_right _ _ |>.trans (by simp))

lemma linesAt (i j : V) (ne : i ≠ j) :
    line (kind G i) (kind G j) (G.A i j) (G.E i j) (U G i j) ∧
    line (kind G j) (kind G i) (G.A i j) (G.E i j) (U G i j) := by
  refine ⟨validLine G i j ne,?_⟩
  rw [G.symm i j,G.E_symm i j,Usymm G i j]
  exact validLine G j i ne.symm

lemma fullSeen (b : s.b = 3) (j : Axis) (i : V) :
    G.q i - G.A i (L.atLow j) ≤ G.seen (L.atLow j) i := by
  have z : 0 ≤ ∑ v ∈ normals G, G.A i v * G.E (L.atLow j) v :=
    sum_nonneg fun v _ => mul_nonneg (G.an _ _) (G.E_nonneg _ _)
  rw [seen,act,L.splitSum,sum3,L.lowEdge,L.lowEdge,L.lowEdge,L.roster.q]
  obtain ⟨_,x,y,w⟩ := L.fullShape b
  fin_cases j <;> norm_num [Shape.E,x,y,w,atLow] at * <;> omega

lemma crossFloor (i : V) (hi : i ∈ normals G) (j : Axis) (ne : i ≠ L.atLow j)
    (b : s.b = 3) :
    Caps.lowerU s (radius G i) j (G.A i (L.atLow j)) (G.E i (L.atLow j)) ≤
      U G i (L.atLow j) := by
  have e : G.q i = radius G i := layerQ G L.roster.loss (radLayer hi rfl)
  rw [Usymm,U,L.lowU j i ne.symm,G.symm (L.atLow j),G.E_symm (L.atLow j),normal G hi,
    Caps.lowerU]
  linarith only [e,L.fullSeen b j i]

lemma edgeFloor (j k : Axis) (ne : j ≠ k) (b : s.b = 3) : 3 ≤ L.mixed j k := by
  have h := L.fullSeen b j (L.atLow k)
  rw [L.lowQ,L.lowAdj] at h
  rw [L.pairU j k ne,viewed]
  obtain ⟨a,x,y,w⟩ := L.fullShape b
  simp [Shape.E,Shape.A,Shape.H,ne,ne.symm,a,x,y,w] at h ⊢
  omega

lemma lowRange (j : Axis) :
    inside s j j ≤ G.red (L.atLow j) ∧
    G.red (L.atLow j) ≤ 2*s.H j-s.B j+inside s j j := by
  have h := L.redRange (L.atLow j)
  simp only [L.lowWeight,L.lowB,L.lowAdj,L.lowEdge,mul_comm (s.A j _)] at h
  rw [inside,three_sum]
  exact h

end Label

namespace Branch
variable (L : Branch G s d)

include L in
lemma tightPairs {i j : V} (hi : i ∈ normals G) (hj : j ∈ normals G) (ne : i ≠ j) :
    Caps.narrow s d (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j) := by
  refine ⟨fun a b => ?_,fun f a b => ?_,fun f a b => ?_⟩
  · have c : ({i,j} : Finset V) ⊆ layer G 3 := by
      exact insert_subset (Label.radLayer hi a) (singleton_subset_iff.mpr (Label.radLayer hj b))
    have h := card_le_card c
    rw [card_pair ne] at h
    have e : ((layer G 3).card : ℤ) = s.N7 := (layerSize G 3).trans L.census.normal6
    omega
  · have z := L.isFinal f
    subst s
    obtain ⟨v,p,e⟩ := L.byPeak f (Label.radLayer hi a)
    rcases p.only j (Label.radLayer hj b) with h|h
    · exact absurd h.symm ne
    subst j
    exact ⟨e,by rw [← e]; exact L.toLabel.peakU p⟩
  have z := L.isFinal f
  subst s
  obtain ⟨v,p,e⟩ := L.byPeak f (Label.radLayer hj b)
  rw [← e]
  exact ⟨(G.symm i j).trans (L.toLabel.topMid p.first i (Label.radLayer hi a)),
    L.toLabel.midU p (Label.radLayer hi a)⟩

include L in
lemma reaches {i : V} (hi : i ∈ normals G) (f : d = 2) (r : (L.star i).r = 1) :
    0 < (L.star i).n3 := by
  have z := L.isFinal (by omega)
  subst s
  obtain ⟨v,w,p,e⟩ := (L.final rfl).2.2
  exact L.toLabel.seesTop p (e.trans f) i (Label.radLayer hi ((L.toLabel.normalRad i hi).trans r))

end Branch

namespace Caps
variable {c : Caps} {f : Ledger} {w : ℤ}

lemma guardOK {p : Prop} [Decidable p] {x : Bool} (h : (!decide p || x) = true)
    (hp : p) : x = true := by simpa [hp] using h

lemma redBounds (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (i : V) :
    0 ≤ G.red i ∧ G.red i ≤ G.w i ∧ G.red i % 2 = 0 :=
  ⟨(G.row_bound i i).1,(G.row_bound i i).2,(G.allCaps i i).2.1⟩

lemma lowBound (L : Label G s) (h : c.lowsOK s f = true) (j : Axis) :
    f.low j (G.red (L.atLow j)) ≤ c.low j := by
  have a := redBounds G (L.atLow j)
  rw [L.lowWeight] at a
  have q := through_ok (lowOK h j) (G.red (L.atLow j)/2) (by omega) (by omega)
  rw [show 2*(G.red (L.atLow j)/2) = G.red (L.atLow j) by omega] at q
  exact of_decide_eq_true (guardOK q (L.lowRange j))

lemma crossBound (L : Label G s) (h : c.crossOK s f = true)
    (i : V) (hi : i ∈ normals G) (j : Axis) :
    f.lh (radius G i) j (G.A i (L.atLow j)) (G.E i (L.atLow j)) (U G i (L.atLow j)) ≤
      c.lh (L.star i).r j (bit (L.star i).mask j) ((L.star i).e j) := by
  have ne : i ≠ L.atLow j := by
    intro e
    have := Triples.normal G hi
    rw [e,L.low] at this
    contradiction
  have b := typeRange G L.roster.loss i (Triples.normal G hi)
  have a := G.zero_one i (L.atLow j)
  have p := through_ok (lowOK (through_ok h (radius G i) b.1 b.2) j)
    (G.A i (L.atLow j)) (by omega) (by omega)
  have z : radius G i = 0 → G.A i (L.atLow j) = 0 := by
    intro e
    by_contra x
    have bad := (admissiblePair G i (L.atLow j) ne).1 (by omega)
      (by rw [Label.tagRad i hi,e]) (by rw [L.lowKind]; exact one_ne_zero)
    exact bad.1 (by rw [L.roster.loss]; decide)
  have t := through_ok (guardOK p z) _ (G.E_nonneg i (L.atLow j)) (Label.capRad hi _)
  have l := Label.linesAt (G := G) i (L.atLow j) ne
  rw [Label.tagRad i hi,L.lowKind] at l
  have q := alongOK t l.1 l.2
  rw [← L.normalRad i hi,show bit (L.star i).mask j = _ from L.mark i j]
  exact of_decide_eq_true (guardOK q (L.crossFloor i hi j ne))

lemma edgeBound (L : Label G s) {j k : Axis} (ne : j ≠ k) (h : c.edgeOK s f j k = true) :
    f.hh j k (L.mixed j k) ≤ c.hh j k := by
  have l := Label.linesAt (G := G) _ _ (L.distinct ne)
  rw [L.lowKind,L.lowKind,L.lowAdj,L.lowEdge] at l
  have q := alongOK h l.1 l.2
  exact of_decide_eq_true (guardOK q (L.edgeFloor j k ne))

lemma starBound (L : Branch G s d) (h : c.starsOK s d f = true)
    (i : V) (hi : i ∈ normals G) :
    f.normal (L.star i) + c.stars (L.star i) ≤ c.normal (L.mask i) := by
  let p := L.star i
  have a (j) : 0 ≤ p.e j := G.E_nonneg _ _
  have B : p.e 0+p.e 1+p.e 2 ≤ p.r := L.toLabel.starSize i hi
  have C := L.toLabel.starCapacity i hi
  have n0 : p.n0 ≤ s.c := C.2.1.trans (by
    change s.c - (if p.mask = 0 then 1 else 0) ≤ s.c
    split <;> omega)
  have n3 : p.n3 ≤ s.N7 := C.2.2.2.1.trans (by
    change s.N7 - (if p.mask = 7 then 1 else 0) ≤ s.N7
    split <;> omega)
  have z := L.toLabel.mask_range i
  have t := guardOK (through_ok h _ z.1 z.2) (L.toLabel.starMember i hi)
  unfold testStar at t
  dsimp only at t
  have b := through_ok t _ (a 0) (by change p.e 0 ≤ p.r; have := a 1; have := a 2; omega)
  have e := through_ok b _ (a 1) (by change p.e 1 ≤ p.r-p.e 0; have := a 2; omega)
  have g := through_ok e _ (a 2) (by change p.e 2 ≤ p.r-p.e 0-p.e 1; omega)
  have m := through_ok g _ C.1 n0
  have u := guardOK m (by
    rintro (⟨x,y⟩|⟨x,y⟩|⟨x,y⟩)
    · exact L.toLabel.saturation i hi 0 x y
    · exact L.toLabel.saturation i hi 1 x y
    exact L.toLabel.saturation i hi 2 x y)
  have v := through_ok u _ C.2.2.1 n3
  have es : ![p.e 0,p.e 1,p.e 2] = p.e := by funext j; fin_cases j <;> rfl
  rw [es] at v
  have q := guardOK v ⟨C,L.reaches hi⟩
  have r : 2*p.r = G.w i := by rw [← L.toLabel.normalRad i hi]; exact twiceR G i
  have A := redBounds G i
  have k := through_ok q (G.red i/2) (by omega) (by change _ ≤ p.r; omega)
  rw [show 2*(G.red i/2) = G.red i by omega] at k
  apply of_decide_eq_true
  apply guardOK k
  have X := L.toLabel.redRange i
  rw [← L.toLabel.starX,← L.toLabel.starB,← r] at X
  refine ⟨X.1,X.2,fun fd top => ?_⟩
  have zf := L.isFinal fd
  subst s
  obtain ⟨j,o,y⟩ := L.byPeak fd (Label.radLayer hi ((L.toLabel.normalRad i hi).trans top))
  exact (L.toLabel.redPeak o).trans_eq y

lemma orderedBound (L : Branch G s d) (h : c.normalsOK s d f w = true)
    {i j : V} (hi : i ∈ normals G) (hj : j ∈ normals G) (ne : i ≠ j)
    (ord : radius G i ≤ radius G j) :
    symmetric f w (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j) ≤
      c.nn (radius G i) (radius G j) := by
  have a := typeRange G L.roster.loss i (Triples.normal G hi)
  have b := typeRange G L.roster.loss j (Triples.normal G hj)
  have u := through_ok (through_ok h (radius G i) a.1 a.2) (radius G j) b.1 b.2
  have x := G.zero_one i j
  have y := through_ok (guardOK u ord) (G.A i j) (by omega) (by omega)
  have t := through_ok y _ (G.E_nonneg i j) (Label.capRad hi j)
  have l := Label.linesAt (G := G) i j ne
  rw [Label.tagRad i hi,Label.tagRad j hj] at l
  exact of_decide_eq_true (guardOK (alongOK t l.1 l.2) (L.tightPairs hi hj ne))

lemma pairBound (L : Branch G s d) (h : c.normalsOK s d f w = true)
    {i j : V} (hi : i ∈ normals G) (hj : j ∈ normals G) (ne : i ≠ j) :
    symmetric f w (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j) ≤
      c.pair (radius G i) (radius G j) := by
  unfold pair
  split
  next b => exact orderedBound L h hi hj ne b
  next b =>
    have t := orderedBound L h hj hi ne.symm (le_of_not_ge b)
    rw [G.symm j i,G.E_symm j i,Usymm G j i] at t
    have e (a z A E u : ℤ) : symmetric f w a z A E u = symmetric f w z a A E u := by
      simp only [symmetric,singleBlue,add_comm (f.nn a z A E u),and_left_comm]
    rw [e]; exact t

def byRadius (s : Shape) (g : ℤ → ℤ) :=
  total (table s.a s.b s.c) fun i => if i.x = 0 then g i.r else 0

def cost (c : Caps) (s : Shape) :=
  2*((eight fun m => s.pop m*c.normal m) + threeSum c.low + sides c.hh) +
    byRadius s fun r => byRadius s (c.pair r) - c.pair r r

lemma countRadius (L : Label G s) (g : ℤ → ℤ) :
    byRadius s g = ∑ i ∈ normals G, g (radius G i) := by
  rw [byRadius,(rep G L.roster.loss L.census).1,L.splitSum]
  simp only [L.lowKind,one_ne_zero,ite_false,sum_const_zero,add_zero]
  exact sum_congr rfl fun i hi => by rw [Label.tagRad i hi]; rfl

lemma countPairs (L : Label G s) (c : Caps) :
    (byRadius s fun r => byRadius s (c.pair r) - c.pair r r) =
    ∑ i ∈ normals G, ∑ j ∈ (normals G).erase i, c.pair (radius G i) (radius G j) := by
  rw [countRadius L]
  exact sum_congr rfl fun i hi => by rw [countRadius L,sum_erase_eq_sub hi]

lemma countMasks (L : Label G s) (g : ℤ → ℤ) :
    (eight fun m => s.pop m*g m) = ∑ i ∈ normals G, g (L.mask i) := by
  rw [L.maskTotal]
  simp only [eight,L.populations 0 (by decide) (by decide),L.populations 1 (by decide) (by decide),
    L.populations 2 (by decide) (by decide),L.populations 3 (by decide) (by decide),
    L.populations 4 (by decide) (by decide),L.populations 5 (by decide) (by decide),
    L.populations 6 (by decide) (by decide),L.populations 7 (by decide) (by decide)]

lemma normalSum (L : Branch G s d) (h : c.normalsOK s d f w = true) :
    2*(∑ i ∈ normals G, ∑ j ∈ (normals G).erase i,
      f.nn (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j)) +
      w*Ledger.eval L.toLabel singleBlue ≤
      byRadius s fun r => byRadius s (c.pair r) - c.pair r r := by
  have b := sum_le_sum (s := normals G) fun i hi =>
    sum_le_sum (s := (normals G).erase i) fun j hj =>
      pairBound L h hi (mem_erase.mp hj).2 (ne_of_mem_erase hj).symm
  have flip : (∑ i ∈ normals G, ∑ j ∈ (normals G).erase i,
      f.nn (radius G j) (radius G i) (G.A i j) (G.E i j) (U G i j)) =
      ∑ i ∈ normals G, ∑ j ∈ (normals G).erase i,
      f.nn (radius G i) (radius G j) (G.A i j) (G.E i j) (U G i j) := by
    have swap (i j : V) :
        f.nn (radius G j) (radius G i) (G.A i j) (G.E i j) (U G i j) =
        f.nn (radius G j) (radius G i) (G.A j i) (G.E j i) (U G j i) := by
      rw [G.symm i j,G.E_symm i j,Usymm G i j]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [swap]
    have off (g : V → V → ℤ) :
        (∑ i ∈ normals G, ∑ j ∈ (normals G).erase i, g i j) =
        ∑ i ∈ normals G, ((∑ j ∈ normals G, g i j) - g i i) :=
      sum_congr rfl fun _ hi => sum_erase_eq_sub hi
    rw [off,off,sum_sub_distrib,sum_sub_distrib]
    rw [sum_comm]
  rw [countPairs L.toLabel]
  simp only [symmetric,sum_add_distrib,← mul_sum,flip] at b
  simp only [two_mul,Ledger.eval,singleBlue,sum_const_zero,zero_add,add_zero,sides] at b ⊢
  exact b

theorem upper (L : Branch G s d) {u : Dual} (h : c.Checked s d u) :
    2*Ledger.eval L.toLabel (u.lines s d) + u.mm1*Ledger.eval L.toLabel singleBlue ≤
      c.cost s := by
  let l := L.toLabel
  let a := u.lines s d
  have stars (i : V) (hi : i ∈ normals G) :
      a.normal (l.star i) + (∑ j, a.lh (radius G i) j (G.A i (l.atLow j))
        (G.E i (l.atLow j)) (U G i (l.atLow j))) ≤ c.normal (l.mask i) := by
    have b := starBound L h.stars i hi
    rw [Caps.stars,three_sum] at b
    exact (add_le_add le_rfl (sum_le_sum fun j _ => crossBound l h.cross i hi j)).trans b
  have z := sum_le_sum stars
  rw [sum_add_distrib] at z
  have y := sum_le_sum (s := univ) fun j _ => lowBound l h.lows j
  have edges := h.edges
  simp only [edgesOK,Bool.and_eq_true] at edges
  have e := add_le_add (add_le_add (edgeBound l (by decide) edges.1.1)
    (edgeBound l (by decide) edges.1.2)) (edgeBound l (by decide) edges.2)
  have p := normalSum L h.normal
  rw [cost,countMasks l,three_sum,Ledger.eval]
  unfold sides
  dsimp only [l,a] at z y e p
  linarith only [z,y,e,p]

end Caps

/-- One linear term in the spectral target, bounded on an integer range. -/
inductive Cut where
  | any
  | eq (z : ℤ)
  | le (z : ℤ)
  | ge (z : ℤ)
  deriving DecidableEq

namespace Cut

def point : Cut → ℤ
  | any => 0
  | eq z | le z | ge z => z

def holds (x : ℤ) : Cut → Prop
  | any => True
  | eq z => x = z
  | le z => x ≤ z
  | ge z => z ≤ x

def sign (k : ℤ) : Cut → Bool
  | any => decide (k = 0)
  | eq _ => true
  | le _ => decide (k ≤ 0)
  | ge _ => decide (0 ≤ k)

lemma bound {t : Cut} {k x : ℤ} (h : holds x t) (v : sign k t = true) :
    k*t.point ≤ k*x := by
  cases t <;> simp only [sign,decide_eq_true_eq,holds,point] at *
  · rw [v]; simp
  · rw [h]
  · exact mul_le_mul_of_nonpos_left h v
  exact mul_le_mul_of_nonneg_left h v

end Cut

structure Tile where
  red : Cut
  seven : Cut
  nine : Cut

def Tile.covers (t : Tile) (r u v : ℤ) :=
  Cut.holds r t.red ∧ Cut.holds u t.seven ∧ Cut.holds v t.nine

def margin (s : Shape) (t : Tile) (c : Caps) (w : Dual) :=
  100*w.r.f.node + den*c.cost s -
    2*den*(w.r.target s.a s.b s.c 24 t.seven.point t.nine.point -
      w.r.w.rmax*t.red.point + w.exceptionalCost)

def certifies (s : Shape) (d : ℤ) (t : Tile) (c : Caps) (w : Dual) :=
  decide (w.valid s d) && decide (w.last → d = 2 ∧ t.red = .eq 124) &&
  Cut.sign (-w.r.w.rmax) t.red && Cut.sign w.r.f.seven t.seven && Cut.sign w.r.f.nine t.nine &&
  decide (margin s t c w < 0)

def excluded (s : Shape) (d : ℤ) (t : Tile) :=
  ∀ (G : BookGraph (4 * 9 + 13) 9 (9 + 6)), Branch G s d → signature G = 24 →
    ¬ t.covers G.redMass (Rate.mult G 7) (Rate.mult G 9)

theorem separate {t : Tile} {c : Caps} {w : Dual}
    (a : c.Checked s d w) (b : w.r.Checked s.N7) (p : certifies s d t c w = true) :
    excluded s d t := by
  intro G L sig h
  simp only [certifies,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨ok,special⟩,r⟩,u⟩,v⟩,gap⟩ := p
  have special' (x : w.last) : d = 2 ∧ G.redMass = 124 := by
    obtain ⟨f,e⟩ := special x
    have m := h.1
    rw [e] at m
    exact ⟨f,m⟩
  have lo := Rate.ledger G L.roster.loss L.census b
  rw [sig] at lo
  have hi := (w.lower G L ok special').trans (Caps.upper L a)
  have pay :
      w.r.target s.a s.b s.c 24 t.seven.point t.nine.point - w.r.w.rmax*t.red.point ≤
      w.r.target s.a s.b s.c 24 (Rate.mult G 7) (Rate.mult G 9) - w.r.w.rmax*G.redMass := by
    unfold Rate.target Rate.lower
    linarith only [Cut.bound h.1 r,Cut.bound h.2.1 u,Cut.bound h.2.2 v]
  unfold margin at gap
  norm_num [den] at lo hi gap
  linarith only [pay,lo,hi,gap]


def Closed (s : Shape) (d : ℤ) :=
  ∀ (G : BookGraph (4 * 9 + 13) 9 (9 + 6)), Branch G s d → signature G = 24 → False

theorem broad
    (h0 : excluded s d ⟨.le 136,.any,.any⟩) : Closed s d := by
  intro G L sig
  exact h0 G L sig ⟨(G.forty_nine_three_red rfl L.roster.loss).2.1,trivial,trivial⟩

theorem splitRed
    (h0 : excluded s d ⟨.le 112,.any,.any⟩)
    (h1 : excluded s d ⟨.eq 118,.any,.any⟩)
    (h2 : excluded s d ⟨.eq 124,.any,.any⟩)
    (h3 : excluded s d ⟨.ge 130,.any,.any⟩) : Closed s d := by
  intro G L sig
  have R : G.redMass % 6 = 4 := (G.forty_nine_three_red rfl L.roster.loss).2.2.1
  specialize h0 G L sig
  specialize h1 G L sig
  specialize h2 G L sig
  specialize h3 G L sig
  simp only [Tile.covers,Cut.holds,and_true] at h0 h1 h2 h3
  omega

theorem splitFinal
    (h0 : excluded s d ⟨.le 112,.any,.any⟩)
    (h1 : excluded s d ⟨.ge 130,.any,.any⟩)
    (h2 : excluded s d ⟨.eq 118,.any,.le 1⟩)
    (h3 : excluded s d ⟨.eq 118,.any,.ge 2⟩)
    (h4 : excluded s d ⟨.eq 124,.le 3,.any⟩)
    (h5 : excluded s d ⟨.eq 124,.any,.ge 2⟩)
    (h6 : excluded s d ⟨.eq 124,.ge 4,.le 1⟩) : Closed s d := by
  intro G L sig
  have R : G.redMass % 6 = 4 := (G.forty_nine_three_red rfl L.roster.loss).2.2.1
  specialize h0 G L sig
  specialize h1 G L sig
  specialize h2 G L sig
  specialize h3 G L sig
  specialize h4 G L sig
  specialize h5 G L sig
  specialize h6 G L sig
  simp only [Tile.covers,Cut.holds,true_and,and_true] at h0 h1 h2 h3 h4 h5 h6
  omega

theorem splitMult
    (h0 : excluded s d ⟨.le 112,.any,.any⟩)
    (h1 : excluded s d ⟨.ge 124,.any,.any⟩)
    (h2 : excluded s d ⟨.eq 118,.any,.le 1⟩)
    (h3 : excluded s d ⟨.eq 118,.any,.ge 3⟩)
    (h4 : excluded s d ⟨.eq 118,.le 3,.any⟩)
    (h5 : excluded s d ⟨.eq 118,.ge 7,.any⟩)
    (h6 : excluded s d ⟨.eq 118,.eq 4,.eq 2⟩)
    (h7 : excluded s d ⟨.eq 118,.eq 5,.eq 2⟩)
    (h8 : excluded s d ⟨.eq 118,.eq 6,.eq 2⟩) : Closed s d := by
  intro G L sig
  have R : G.redMass % 6 = 4 := (G.forty_nine_three_red rfl L.roster.loss).2.2.1
  specialize h0 G L sig
  specialize h1 G L sig
  specialize h2 G L sig
  specialize h3 G L sig
  specialize h4 G L sig
  specialize h5 G L sig
  specialize h6 G L sig
  specialize h7 G L sig
  specialize h8 G L sig
  simp only [Tile.covers,Cut.holds,true_and,and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  omega

theorem close0 : Closed ⟨2,4,0,1,1⟩ (-1) :=
  broad
    (separate Loss3Link0.graph Loss3Link0.spectrum (by decide +kernel))

theorem close1 : Closed ⟨2,2,0,1,1⟩ (-1) :=
  broad
    (separate Loss3Link1.graph Loss3Link1.spectrum (by decide +kernel))

theorem close2 : Closed ⟨3,2,1,0,0⟩ (-1) :=
  broad
    (separate Loss3Link2.graph Loss3Link2.spectrum (by decide +kernel))

theorem close3 : Closed ⟨3,2,1,1,0⟩ (-1) :=
  broad
    (separate Loss3Link3.graph Loss3Link3.spectrum (by decide +kernel))

theorem close4 : Closed ⟨3,2,1,1,1⟩ (0) :=
  broad
    (separate Loss3Link4.graph Loss3Link4.spectrum (by decide +kernel))

theorem close5 : Closed ⟨3,2,1,1,1⟩ (1) :=
  splitRed
    (separate Loss3Link5.graph Loss3Link5.spectrum (by decide +kernel))
    (separate Loss3Link6.graph Loss3Link6.spectrum (by decide +kernel))
    (separate Loss3Link7.graph Loss3Link7.spectrum (by decide +kernel))
    (separate Loss3Link8.graph Loss3Link8.spectrum (by decide +kernel))

theorem close6 : Closed ⟨3,2,1,1,1⟩ (2) :=
  splitFinal
    (separate Loss3Link9.graph Loss3Link9.spectrum (by decide +kernel))
    (separate Loss3Link10.graph Loss3Link10.spectrum (by decide +kernel))
    (separate Loss3Link11.graph Loss3Link11.spectrum (by decide +kernel))
    (separate Loss3Link12.graph Loss3Link12.spectrum (by decide +kernel))
    (separate Loss3Link13.graph Loss3Link13.spectrum (by decide +kernel))
    (separate Loss3Link14.graph Loss3Link14.spectrum (by decide +kernel))
    (separate Loss3Link15.graph Loss3Link15.spectrum (by decide +kernel))

theorem close7 : Closed ⟨3,2,2,0,0⟩ (-1) :=
  broad
    (separate Loss3Link16.graph Loss3Link16.spectrum (by decide +kernel))

theorem close8 : Closed ⟨2,3,0,1,1⟩ (-1) :=
  broad
    (separate Loss3Link17.graph Loss3Link17.spectrum (by decide +kernel))

theorem close9 : Closed ⟨3,3,1,0,0⟩ (-1) :=
  broad
    (separate Loss3Link18.graph Loss3Link18.spectrum (by decide +kernel))

theorem close10 : Closed ⟨3,3,1,1,0⟩ (-1) :=
  splitMult
    (separate Loss3Link19.graph Loss3Link19.spectrum (by decide +kernel))
    (separate Loss3Link20.graph Loss3Link20.spectrum (by decide +kernel))
    (separate Loss3Link21.graph Loss3Link21.spectrum (by decide +kernel))
    (separate Loss3Link22.graph Loss3Link22.spectrum (by decide +kernel))
    (separate Loss3Link23.graph Loss3Link23.spectrum (by decide +kernel))
    (separate Loss3Link24.graph Loss3Link24.spectrum (by decide +kernel))
    (separate Loss3Link25.graph Loss3Link25.spectrum (by decide +kernel))
    (separate Loss3Link26.graph Loss3Link26.spectrum (by decide +kernel))
    (separate Loss3Link27.graph Loss3Link27.spectrum (by decide +kernel))

theorem close11 : Closed ⟨3,3,1,1,1⟩ (-1) :=
  splitMult
    (separate Loss3Link28.graph Loss3Link28.spectrum (by decide +kernel))
    (separate Loss3Link29.graph Loss3Link29.spectrum (by decide +kernel))
    (separate Loss3Link30.graph Loss3Link30.spectrum (by decide +kernel))
    (separate Loss3Link31.graph Loss3Link31.spectrum (by decide +kernel))
    (separate Loss3Link32.graph Loss3Link32.spectrum (by decide +kernel))
    (separate Loss3Link33.graph Loss3Link33.spectrum (by decide +kernel))
    (separate Loss3Link34.graph Loss3Link34.spectrum (by decide +kernel))
    (separate Loss3Link35.graph Loss3Link35.spectrum (by decide +kernel))
    (separate Loss3Link36.graph Loss3Link36.spectrum (by decide +kernel))

theorem close12 : Closed ⟨3,3,2,0,0⟩ (-1) :=
  splitMult
    (separate Loss3Link37.graph Loss3Link37.spectrum (by decide +kernel))
    (separate Loss3Link38.graph Loss3Link38.spectrum (by decide +kernel))
    (separate Loss3Link39.graph Loss3Link39.spectrum (by decide +kernel))
    (separate Loss3Link40.graph Loss3Link40.spectrum (by decide +kernel))
    (separate Loss3Link41.graph Loss3Link41.spectrum (by decide +kernel))
    (separate Loss3Link42.graph Loss3Link42.spectrum (by decide +kernel))
    (separate Loss3Link43.graph Loss3Link43.spectrum (by decide +kernel))
    (separate Loss3Link44.graph Loss3Link44.spectrum (by decide +kernel))
    (separate Loss3Link45.graph Loss3Link45.spectrum (by decide +kernel))


def shapes : List Shape :=
  [⟨2,4,0,1,1⟩,⟨2,2,0,1,1⟩,⟨3,2,1,0,0⟩,⟨3,2,1,1,0⟩,⟨3,2,1,1,1⟩,⟨3,2,2,0,0⟩,
   ⟨2,3,0,1,1⟩,⟨3,3,1,0,0⟩,⟨3,3,1,1,0⟩,⟨3,3,1,1,1⟩,⟨3,3,2,0,0⟩]

theorem complete (h : s.valid) : s ∈ shapes := by
  have check : (through 3 fun a => through 4 fun c => through 2 fun x =>
      through 2 fun y => through 2 fun z =>
        let t := Shape.mk a c x y z
        !decide t.valid || decide (t ∈ shapes)) = true := by decide +kernel
  have v := h
  unfold Shape.valid Shape.b exceptional at v
  have i := through_ok check s.a (by omega) (by omega)
  have j := through_ok i s.c (by omega) (by omega)
  have k := through_ok j s.x (by omega) (by omega)
  have l := through_ok k s.y (by omega) (by omega)
  have m := through_ok l s.z (by omega) (by omega)
  exact of_decide_eq_true (Caps.guardOK m h)

theorem finish (L : Branch G s d) (sig : signature G = 24) : False := by
  have h := complete L.toLabel.valid
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := L.ordinary (by decide)
    subst d
    exact close0 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close1 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close2 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close3 G L sig
  · obtain ⟨a,b,_⟩ := L.final rfl
    interval_cases d
    · exact close4 G L sig
    · exact close5 G L sig
    · exact close6 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close7 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close8 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close9 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close10 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close11 G L sig
  · have h := L.ordinary (by decide)
    subst d
    exact close12 G L sig

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples

namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph
open Cert.Triples

theorem exclude_three (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -3) : False := by
  obtain ⟨a,b,c,q⟩ := Three.census G t
  obtain ⟨sig,e⟩ := Cert.Triples.reduce G t q
  obtain ⟨s,⟨L⟩⟩ := label G t q e
  obtain ⟨d,⟨B⟩⟩ := branch G L
  exact finish B sig

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
