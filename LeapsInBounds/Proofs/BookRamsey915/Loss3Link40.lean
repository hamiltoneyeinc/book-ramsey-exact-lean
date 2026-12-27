module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data40

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link40
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 3. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-1747152285709, 0, 0, 0, 0, 461037455679, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 38362773350085, -5706636650465, -6065288907736, 0, -1522363357345, 0, 0, -3101851851852, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -989387918996, -11425239799832, -1888798859429, 307347849911, -462328557828, -21953417851, -21953417851, -5670429041852, 16933163, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 25955997563340, -16666666666667, -146629506863, 381916217452, -27501038130, -27279729818, -27279729818, -373348915072, 0, 0, 0, 0, 0, 0⟩ else
    ⟨925983407697, -50000000000000, 16666666666667, -14755781967265, -3858807128778, -3333333333333, 0, 1851851851852, -4616716426408, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98731295256458, -9283391332570, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98731295256458, -9283391332570, 567950996032, -239881302296, -259511083749, -103439033407, -7300545957, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98750876013341, -9282040212189, 564090298842, -239570888153, -252570371626, -103596893835, -7317479120, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99223198506292, -9306942556636, 179968442284, -235455333621, 99848949895, -93198693393, -13357551556, 0, 0⟩ else
    ⟨-100000000000000, -9411826652820, 423455169681, -371812508197, 807577116214, -44143508668, -29253963807, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2014939025743, -189455151056, 23889438840, -3375890543, 24490702300, -3606469512, -797931246, 278901194, -61436558⟩, 247379833, -44682752458, 0, 0, 0, 0, 0, 0, 0, -47740252112, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 5558178⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨133651520, 0, 84445024⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4646484705, 1471951504, 0⟩ else
    ⟨3587614985, 8027207516, 0⟩

def rate : Rate := ⟨raw, Loss3Data40.form, 9173632399537, 9283391332570, prices, 0, 246958278⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -16368706775478 else if j = 1 then -16517686721072 else -16666666666667)
def red (j : Axis) : ℤ :=
  (if j = 0 then -297959891189 else if j = 1 then -148979945594 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -28229348842631 else -28229348842631) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -28229348842631) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 2531613607899 else if t = 1 then -3670736102370 else if t = 2 then -5791531915031 else -16289158442994) else if i = 1 then (if t = 0 then 0 else if t = 1 then 2991627342423 else if t = 2 then 9090909090909 else 12644452041720) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 2133754914519 else 8800532043367) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -156892264438 else if t = 1 then -154817504319 else if t = 2 then -99488306329 else 1631207034720) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -614171738849) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2424419679930) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3780099801336))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7654455591296 else if i = 1 then -1546054363718 else if i = 2 then -6587730402492 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3818577190000) else (if t = 2 then 0 else -1579788446686))

def dual : Dual := ⟨rate, mass, red, seen, 5178474463499, pack, adj, cn, eq, mix, 0, 0, 3650272978, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 90318213432290 else if m = 1 then -208097038492192 else if m = 2 then -208097038492192 else if m = 3 then -86328752957400 else if m = 4 then -206189147219628 else if m = 5 then -84229905002387 else if m = 6 then -84229905002387 else -16980322921119)
def low (j : Axis) : ℤ :=
  (if j = 0 then -103222268366118 else if j = 1 then -103669208202903 else -79521692854807)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 4079198875388 else if t = 1 then 1090552644789 else if t = 2 then -550801840435 else -23971916185432) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12589453429388 else if t = 2 then 17014110545047 else 17241446123508) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 19083243847272 else 34673556531145) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999997092))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -3227262189753 else if e = 1 then -36560595523086 else if e = 2 then -36560595523086 else -36560595523086) else -36560595523086) else if i = 1 then (if a = 0 then (if e = 0 then 17411023839489 else if e = 1 then 52282156296269 else if e = 2 then -2699012831232 else -2699012831232) else (if e = 0 then 26401186348067 else if e = 1 then 56317314259738 else if e = 2 then -2699012831232 else -2699012831232)) else if i = 2 then (if a = 0 then (if e = 0 then 16920887923763 else if e = 1 then 68276983952933 else if e = 2 then 119782059927698 else 37890415680354) else (if e = 0 then -12109584319646 else if e = 1 then 34291507164417 else if e = 2 then -62109584319646 else 37890415680354)) else (if a = 0 then 144838168033043 else (if e = 0 then 11504834699710 else if e = 1 then 50725741277770 else if e = 2 then 144838168033043 else 44838168033043)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -73287712082303 else -164650460991194) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -164650460991194) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data40.points
  intervals := ⟨Loss3Data40.negative,Loss3Data40.positive,Loss3Data40.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link40
