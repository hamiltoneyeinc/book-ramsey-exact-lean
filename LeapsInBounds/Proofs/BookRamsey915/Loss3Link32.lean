module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data32

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link32
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 4. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 269527238829, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1264025609844, 100000000000000, -2350944965734, -5347909230050, 177841622155, -1197812638039, -17784162215, 0, -1383811179753, 15728494753, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 27404820963076, -3923008629175, -2040613216377, 365535816430, -344636160486, -26109701174, -26109701174, 2597061520502, 7272689654, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 5535872786315, -16666666666667, -1581930508991, 717150024702, -264724492960, 8892081108, 8892081108, -2571722742396, 0, 1015452165, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -21052507748731, 603839715020, -2939631955427, 17784162215, -282855486913, -226289842387, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98930260770364, -3213594766352, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98930260770364, -3213594766352, 1720710327903, 28199750015, -442368428282, -112623507745, -6836413646, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98957465786489, -3215182456134, 1703495139610, 26488664536, -405005321538, -112253427091, -7272689654, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99046197887258, -3221038436115, 1671359054862, 25690471806, -360664035405, -111854806379, -7876628942, 0, 0⟩ else
    ⟨-98943137607776, -3214456735107, 1719450009222, 25332382039, -329358963093, -112178343430, -8892081108, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -64149066535, 51177113320, -222264240, -22652648376, -2249035157, 40842910, 9909100, 120501298⟩, -2805015421, -44682752458, 0, 0, 0, 0, 0, 0, 0, -679610157238, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨7738800368, 0, 4393156634⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨221604112, 99230611, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨860346607, 465229360, 0⟩ else
    ⟨91187913, 53873047, 0⟩

def rate : Rate := ⟨raw, Loss3Data32.form, 31198595959348, 3213594766352, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  71136648862
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49612589440558 else -49368635806857) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49612589440558) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5762314361945 else if t = 1 then -5269562713222 else if t = 2 then -6666666666667 else -49769531565641) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4912266493556 else if t = 2 then 9090909090909 else 6904784247600) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 422607809762 else 29821441683728) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 282897654998 else if t = 1 then -284079587779 else if t = 2 then -837040683576 else 7567910505156) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 590316401666) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6816936653817) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -1413206321589 else if i = 2 then 7142857142857 else 6516539670473)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2296421871374) else (if t = 2 then 0 else 2676736607154))

def dual : Dual := ⟨rate, mass, red, seen, 509387376293, pack, adj, cn, eq, mix, 71136648862, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -229694653375741 else if m = 1 then -166265791327455 else if m = 2 then -166265791327455 else if m = 3 then -105373037805886 else if m = 4 then -166265791327455 else if m = 5 then -105373037805886 else if m = 6 then -105373037805886 else -307351382365570)
def low (j : Axis) : ℤ :=
  (if j = 0 then -92868576733074 else if j = 1 then -92868576733076 else -92868576733078)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -7355339029944 else if t = 1 then 3153980163469 else if t = 2 then 9803419931172 else -100000000000001) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11993466618634 else if t = 2 then 15480522873133 else 77779916926) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 14312644839438 else 91889164732089) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -1886690671803 else if e = 1 then -35220024005136 else if e = 2 then -35220024005136 else -35220024005136) else -35220024005136) else if i = 1 then (if a = 0 then (if e = 0 then 14263952377133 else if e = 1 then 30429510649746 else if e = 2 then 11244736223650 else 11244736223650) else (if e = 0 then 91545527778186 else if e = 1 then 107039128895910 else if e = 2 then 11244736223650 else 11244736223650)) else if i = 2 then (if a = 0 then (if e = 0 then 14313254242838 else if e = 1 then 17817343739933 else if e = 2 then 21565386870731 else 31542320730837) else (if e = 0 then 22202789636448 else if e = 1 then 25461741871826 else if e = 2 then -68457679269163 else 31542320730837)) else (if a = 0 then (if e = 0 then 64216205877619 else if e = 1 then 64216205877619 else if e = 2 then 64216205877619 else -35783794122381) else (if e = 0 then -5275119711143 else if e = 1 then 17731744550599 else if e = 2 then -35783794122381 else -35783794122381)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -153565711636024 else -153565711636024) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -153565711636024) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data32.points
  intervals := ⟨Loss3Data32.negative,Loss3Data32.positive,Loss3Data32.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link32
