module
public import LeapsInBounds.Proofs.BookRamsey915.SpectralCert

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Columns
open Bernstein GenericCert

structure Kind where
  x : ℤ
  r : ℤ
  deriving DecidableEq

def Kind.d (i : Kind) := i.x*(4-i.x)
def Kind.v (i : Kind) := 2*i.r + if i.x = 1 then 1 else 0
def Kind.t (i : Kind) := 4-2*i.x
def Kind.g (i : Kind) (B : ℤ) := (3+i.d)*i.x + B
def Kind.f (i : Kind) (R : ℤ) := i.t*i.d + i.x + 2*(R-i.r)
def Kind.m (i : Kind) := i.d^2 + i.x^2
def Kind.cube (i : Kind) (B : ℤ) := i.d^3 + (3+2*i.d)*i.x^2 + 2*i.x*B

structure Row where
  deg : ℤ
  q : ℤ
  e : ℤ
  b : ℤ
  red : ℤ
  tu : ℤ
  ut : ℤ
  u1 : ℤ
  uk : ℤ
  qmin : ℕ
  qmax : ℕ
  cls : ℤ
  n0 : ℤ
  n1 : ℤ
  n2 : ℤ

def Row.count (a : Row) (x : ℤ) := if x = 0 then a.n0 else if x = 1 then a.n1 else a.n2

structure Weights where
  row : Kind → Row
  localPoly : Kind → Moments
  border : Moments
  norm : ℤ
  energy : ℤ
  low : ℤ
  mass : ℤ
  doubles : ℤ
  cleanCap : ℕ
  cleanLow : ℕ
  cleanPos : ℕ
  redmin : ℕ
  rmax : ℤ
  t2 : ℕ

def vertex (w : Weights) (h b : ℤ) (i : Kind) (B R : ℤ) :=
  let a := w.row i
  let x := i.x
  let z := h-6
  let Q := h+2*b
  let third := 27+9*h+22*b
  let g := i.g B
  let f := i.f R
  let residual := i.v^2 + f^2 - 65*i.m + 4*i.cube B
  let clean := if x = 0 ∧ i.r = 0 then (49:ℤ) else 0
  let p := w.localPoly i
  let t := w.border
  a.deg*(x-23) + a.q*((if x = 0 then 0 else 1)-i.r-(h-3)/2)
  - a.e*(2*i.r) - a.b*B - a.red*R
  + a.tu*(z+i.t*i.v-65*x+4*g) + a.ut*(i.v+i.t*f-65*i.d+4*i.m)
  + a.u1*(i.v+f-47*x-(3-4*x)*i.d-6*i.r+4*B)
  + a.uk*(3*i.v+x*f-z*x-i.d*i.v) + ((a.qmax:ℤ)-a.qmin)*residual
  - 48*a.cls + a.count x - a.n0*(49-h+b) - a.n1*(h-2*b) - a.n2*b
  + w.norm*(4*(9+Q)^2+3*z^2-65*third+49*(4*g^2+2*z*x*i.v+i.d*i.v^2-65*x*B))
  + w.energy*(49*(i.v^2+4*x*B)+z^2+4*third-65*(9+Q))
  + w.low*(49*x-h) + w.mass*(98*i.r-3*(49-Q))
  + w.doubles*((if x = 2 then 49 else 0)-b)
  + w.cleanCap*(14-clean) + w.cleanLow*(2*clean+52-h-3*Q) + w.cleanPos*(clean-1)
  + w.redmin*(49*R-8) - w.rmax*R + w.t2*(49*(8000*R+1982*i.m)+1982*12-1194000)
  - (p.a+p.b*i.t+p.c*i.d+p.d*f+p.e*i.m+p.f*(i.d*f+x*i.v)+p.g*(f^2+i.v^2))
  - (t.a-2*t.b+3*t.c+t.d*z+t.e*(9+Q)+t.f*(3*z+49*x*i.v)+t.g*(z^2+49*i.v^2)
      + t.h*(z*(9+Q)+49*i.v*g)+t.i*((9+Q)^2+49*g^2))

def directed (w : Weights) (i j : Kind) (A e U : ℤ) :=
  let a := w.row i
  let p := w.localPoly i
  let res := U^2 - 65*e^2 + 4*e^2*(2*i.d+j.d)
  a.cls + a.count j.x + a.deg*A + a.q*(A*j.x) + a.e*e + a.b*(e*j.x) + a.red*(A*e)
  + a.tu*((2*A-1)*j.v) + a.ut*((2*A-1)*U+4*e^2) + a.u1*U + a.uk*(U*j.x-e*j.v)
  - a.qmin*res + a.qmax*(res+4*e^2*(2*j.r-e))
  + w.norm*(49*i.v*e*j.v) + w.t2*(49*1982*e^2)
  - (p.e*e^2+p.f*(e*U)+p.g*U^2)

def edge (w : Weights) (i j : Kind) (A e U : ℤ) :=
  directed w i j A e U + directed w j i A e U

def base (i j : Kind) (A e : ℤ) := i.x+i.d*(2*A-1)+(5-2*j.x)*e-2*i.r
def cap (i : Kind) := min (2*i.r) (i.r + if i.x = 0 then 0 else if i.x = 1 then 2 else 3)

def allowed (h b : ℤ) (i : Kind) : Prop :=
  0 ≤ i.x ∧ i.x ≤ (if b = 0 then 1 else 2) ∧ i.x ≤ i.r ∧
  2*i.r ≤ h+3-(if i.x = 2 then 2 else 0) ∧ (h = 3 → i.x = 1 → 2 ≤ i.r)

instance (h b : ℤ) (i : Kind) : Decidable (allowed h b i) := by unfold allowed; infer_instance

def maxB (h b : ℤ) (i : Kind) :=
  if h = 3 then i.r-i.x else if b > (if i.x = 2 then 1 else 0) then 4*i.r else 2*i.r

def line (i j : Kind) (A e U : ℤ) : Prop :=
  base i j A e ≤ U ∧ U ≤ base i j A e + 2*(2*i.r-e) ∧ (U-base i j A e)%2 = 0

instance (i j : Kind) (A e U : ℤ) : Decidable (line i j A e U) := by unfold line; infer_instance

def admissible (h : ℤ) (i j : Kind) (A e : ℤ) : Prop :=
  (A = 1 → i = ⟨0,0⟩ → j.x ≠ 0 → h ≠ 3 ∧ j.x < j.r) ∧
  (A = 1 → j = ⟨0,0⟩ → i.x ≠ 0 → h ≠ 3 ∧ i.x < i.r) ∧
  (i = ⟨1,1⟩ → j = ⟨1,1⟩ → e = 0) ∧
  (h = 3 → i = ⟨1,3⟩ → j = ⟨1,3⟩ → A = 1) ∧
  (h = 3 → i.x = 1 → j.x = 1 → e < min i.r j.r)

set_option synthInstance.maxSize 512 in
instance (h : ℤ) (i j : Kind) (A e : ℤ) : Decidable (admissible h i j A e) := by
  unfold admissible; infer_instance

def through (hi : ℤ) (p : ℤ → Bool) := visit (fun i => p i) 0 (hi+1).toNat

theorem through_ok {hi : ℤ} {p : ℤ → Bool} (h : through hi p = true)
    (i : ℤ) (l : 0 ≤ i) (u : i ≤ hi) : p i = true := by
  have t := visited (i := i.toNat) h (by omega) (by omega)
  simpa only [Int.toNat_of_nonneg l] using t

def each (h b : ℤ) (p : Kind → Bool) :=
  through 2 fun x => through ((h+3)/2) fun r =>
    !decide (allowed h b ⟨x,r⟩) || p ⟨x,r⟩

theorem each_ok {h b : ℤ} {p : Kind → Bool} (a : each h b p = true)
    (i : Kind) (hi : allowed h b i) : p i = true := by
  have t := hi
  unfold allowed at t
  have z := through_ok (through_ok a i.x (by omega) (by omega)) i.r (by omega) (by omega)
  simpa [hi] using z

structure Ceilings where
  vtx : Kind → ℤ
  pair : Kind → Kind → ℤ

def checkVertex (w : Weights) (h b : ℤ) (c : Ceilings) (i : Kind) :=
  through (maxB h b i) fun B => through i.r fun r =>
    decide (vertex w h b i B (2*r) ≤ c.vtx i)

def checkEdge (w : Weights) (h : ℤ) (c : Ceilings) (i j : Kind) :=
  through 1 fun A => through (min (cap i) (cap j)) fun e =>
    !decide (admissible h i j A e) || through (2*i.r-e) fun v =>
      let U := base i j A e + 2*v
      !decide (line j i A e U) || decide (edge w i j A e U ≤ c.pair i j)

def before (i j : Kind) := i.x < j.x ∨ i.x = j.x ∧ i.r ≤ j.r

instance (i j : Kind) : Decidable (before i j) := by unfold before; infer_instance

def verify (w : Weights) (h b : ℤ) (c : Ceilings) :=
  each h b fun i => checkVertex w h b c i && each h b fun j =>
    !decide (before i j) || checkEdge w h c i j

theorem vertex_ok {w : Weights} {h b : ℤ} {c : Ceilings} (a : verify w h b c = true)
    {i : Kind} (hi : allowed h b i) {B R : ℤ} (hb : 0 ≤ B ∧ B ≤ maxB h b i)
    (hr : 0 ≤ R ∧ R ≤ 2*i.r ∧ R%2 = 0) : vertex w h b i B R ≤ c.vtx i := by
  have pair := each_ok a _ hi
  rw [Bool.and_eq_true] at pair
  have v := pair.1
  have f := through_ok (through_ok v B hb.1 hb.2) (R/2) (by omega) (by omega)
  simpa only [decide_eq_true_eq,show 2*(R/2)=R by omega] using f

theorem edge_ok {w : Weights} {h b : ℤ} {c : Ceilings} (a : verify w h b c = true)
    {i j : Kind} (hi : allowed h b i) (hj : allowed h b j) (ord : before i j)
    {A e U : ℤ} (ha : A = 0 ∨ A = 1) (he : 0 ≤ e ∧ e ≤ min (cap i) (cap j))
    (ok : admissible h i j A e) (l : line i j A e U) (r : line j i A e U) :
    edge w i j A e U ≤ c.pair i j := by
  have pair := each_ok a _ hi
  rw [Bool.and_eq_true] at pair
  have v := each_ok pair.2 _ hj
  have q : checkEdge w h c i j = true := by simpa [ord] using v
  have z := through_ok (through_ok q A (by omega) (by omega)) e he.1 he.2
  have x : through (2*i.r-e) (fun v =>
      !decide (line j i A e (base i j A e+2*v)) ||
      decide (edge w i j A e (base i j A e+2*v) ≤ c.pair i j)) = true := by
    simpa [ok] using z
  unfold line at l
  have g := through_ok x ((U-base i j A e)/2) (by omega) (by omega)
  simpa [show base i j A e+2*((U-base i j A e)/2)=U by omega,r] using g

end LeapsInBounds.Proofs.BookRamsey915.Columns
