module
public import LeapsInBounds.Proofs.BookRamsey915.Grid

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.SpectralCert
open Grid Bernstein

/-- Kernel corrections are affine in t. The clean coordinate has support
only on the kernel. -/
structure Piece where
  poly : Moments
  constant : ℤ
  slope : ℤ
  clean : Bool

structure Form where
  pieces : List Piece
  terms : List Term
  sign : ℤ
  seven : ℤ
  nine : ℤ
  node : ℤ

def Form.active (f : Form) := (f.pieces.filter fun p => !p.clean).map Piece.poly

def atInt (p : Moments) (t k : ℤ) :=
  p.a + p.b*t + p.c*k + p.d*(t*k) + p.e*k^2 + p.f*(t*k^2) + p.g*(t^2*k^2) +
    p.h*(t*k^3) + p.i*k^4

def atoms (s : ℤ) (f : Form) : Bool :=
  decide (256*s ≤ 129^2 ∧ 0 < den) && f.pieces.all fun p =>
    let a := p.poly.a + p.constant
    let b := p.poly.b + p.slope
    decide (den*(16*a-129*b) ≤ 16*f.node ∧ den*(16*a+129*b) ≤ 16*f.node) &&
    (p.clean || [7,9].all fun t : ℤ =>
      let k := (s-t^2)/4
      decide (4*k = s-t^2 ∧ den*(atInt p.poly t k + f.sign +
        (if t = 7 then f.seven else f.nine)) ≤ f.node))

def bands (s lo hi : ℤ) (f : Form) (neg pos : List Segment) :=
  chain s (f.node+den*f.sign) (-lo) f.terms f.active (-hi) neg &&
  chain s (f.node-den*f.sign) hi f.terms f.active lo pos

noncomputable def contribution (f : Form) (p : Piece) (t k : ℝ) :=
  value p.poly t k +
  if k = 0 then p.constant + p.slope*t
  else (if 0 ≤ t then (f.sign:ℝ) else -f.sign) +
    if t = 7 then (f.seven:ℝ) else if t = 9 then f.nine else logs t f.terms

theorem kernel {s : ℤ} {f : Form} (h : atoms s f = true) {p : Piece} (hp : p ∈ f.pieces)
    {t : ℝ} (eq : (s:ℝ) = t^2) :
    (den:ℝ) * contribution f p t 0 ≤ f.node := by
  simp only [atoms,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨l,r⟩ := (h.2 p hp).1
  have cap : 256*(s:ℝ) ≤ 129^2 := by exact_mod_cast h.1.1
  have a : -129 ≤ 16*t ∧ 16*t ≤ 129 := by rw [eq] at cap; constructor <;> nlinarith
  let A := p.poly.a+p.constant
  let B := p.poly.b+p.slope
  have L : (den:ℝ)*(16*A-129*B) ≤ 16*f.node := by exact_mod_cast l
  have R : (den:ℝ)*(16*A+129*B) ≤ 16*f.node := by exact_mod_cast r
  have z : (den:ℝ) * ((A:ℝ)+B*t) ≤ f.node := by
    rcases le_total 0 ((den:ℝ)*B) with e|e
    · linarith only [R,mul_le_mul_of_nonneg_left a.2 e]
    linarith only [L,mul_le_mul_of_nonpos_left a.1 e]
  simp [contribution,value]
  unfold A B at z
  push_cast at z
  linarith only [z]

lemma isolated {s : ℤ} {f : Form} (h : atoms s f = true) {p : Piece} (hp : p ∈ f.pieces)
    (live : p.clean = false) {t k : ℝ} (eq : 4*k = s-t^2) (nk : k ≠ 0)
    (ht : t = 7 ∨ t = 9) :
    (den:ℝ) * contribution f p t k ≤ f.node := by
  simp only [atoms,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have test := (h.2 p hp).2
  simp only [live,Bool.false_or,List.all_eq_true,decide_eq_true_eq] at test
  obtain ⟨j,hj,hjt⟩ : ∃ j : ℤ, j ∈ [7,9] ∧ (j:ℝ) = t := by
    rcases ht with e|e
    · exact ⟨7,by simp,by norm_num [e]⟩
    exact ⟨9,by simp,by norm_num [e]⟩
  let l := (s-j^2)/4
  obtain ⟨a,b⟩ := test j hj
  have d : 4*(l:ℝ) = (s:ℝ)-(j:ℝ)^2 := by exact_mod_cast a
  have e : k = (l:ℝ) := by rw [hjt] at d; linarith
  have w : (den:ℝ)*(value p.poly j l + f.sign +
      (if j = 7 then (f.seven:ℝ) else f.nine)) ≤ f.node := by
    unfold value
    unfold atInt at b
    split_ifs at b ⊢ with z <;> exact_mod_cast b
  rw [hjt,← e] at w
  have z : (j = 7) ↔ t = 7 := by rw [← hjt]; norm_cast
  simp only [z] at w
  simp only [contribution,ite_eq_right nk,ite_eq_left (show 0 ≤ t by rcases ht with x|x <;> linarith)]
  rcases ht with y|y <;> norm_num [y,← add_assoc] at w ⊢ <;> exact w

theorem sound {s lo hi : ℤ} {f : Form} {neg pos : List Segment}
    (a : atoms s f = true) (b : bands s lo hi f neg pos = true)
    {p : Piece} (hp : p ∈ f.pieces) {t k : ℝ} (eq : 4*k = s-t^2)
    (low : lo ≤ 32*|t|) (high : 32*|t| ≤ hi)
    (support : p.clean = true → k = 0)
    (nz : k ≠ 0 → t ≠ 7 → t ≠ 9 → ∀ g ∈ f.terms, Term.eval g t ≠ 0) :
    (den:ℝ) * contribution f p t k ≤ f.node := by
  by_cases hk : k = 0
  · subst k; exact kernel a hp (by linarith)
  have live : p.clean = false := Bool.eq_false_iff.mpr (mt support hk)
  by_cases ht : t = 7 ∨ t = 9
  · exact isolated a hp live eq hk ht
  obtain ⟨x,y⟩ := not_or.mp ht
  have nn := nz hk x y
  have mem : p.poly ∈ f.active := List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [live]⟩,rfl⟩
  rw [bands,Bool.and_eq_true] at b
  simp only [contribution,ite_eq_right hk,ite_eq_right x,ite_eq_right y]
  split
  next h =>
    rw [abs_of_nonneg h] at low high
    have m := covered b.2 mem eq low high nn
    push_cast at m
    linarith only [m]
  next h =>
    rw [abs_of_neg (lt_of_not_ge h)] at low high
    have m := covered b.1 mem eq (by push_cast; linarith) (by push_cast; linarith) nn
    push_cast at m
    linarith only [m]

end LeapsInBounds.Proofs.BookRamsey915.SpectralCert
