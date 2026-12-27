module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data8

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link8
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_1, branch 3. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -101932266788, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 79906565844742, -21244602143864, -5970144087769, 17304795732136, -1489785095613, -1982294622, 0, -2334593461591, 154814619, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 25860281225609, -25000000000000, -1661610491811, 17255352716495, -409419932005, -5740151707, -4171225696, -6250000000000, 0, 553876206, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -31678494370761, 8740243512041, 12089027742480, -50000000000000, 3030303030303, 1775610317, 206684305, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -7264259285377, 16666666666667, -50000000000000, 16666666666667, -3333333333333, 1982294622, 864005226296, 1000363284566, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99148651646604, -10633587151145, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99151337932966, -10633920333950, -11244992945, -326993711222, -73674018325, -14082698804, 836332692, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99152327198871, -10633131268693, -25271362627, -324612709460, -126746285050, -12015855752, 1338339211, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -10738255033557, -430664029850, -379301338918, 191586309239, -16624462262, -3465871295, 0, 0⟩ else
    ⟨-100000000000000, -10738255033557, 655711988199, -249262535289, 13346589929, -32930892788, -2663391548, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -219148061909, 5433234333, -6111586925, -2744851675, -263826886, 43723336, -38345350, 12977830⟩, -72069571, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨114823868, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 20823925, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 0, 28492653⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨114823868, 0, 0⟩ else
    ⟨114823868, 6541742651, 0⟩

def rate : Rate := ⟨raw, Loss3Data8.form, 133278550927, 10633587151145, prices, 770140281, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -17180044215849 else if j = 1 then -24809388042761 else -24809388042760)
def red (j : Axis) : ℤ :=
  (if j = 0 then -7629343826912 else if j = 1 then 0 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -42312189726649 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -42312189726649 else if k = 1 then -46126861640105 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 3106841835279 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -42595115786722) else if i = 1 then (if t = 0 then 0 else if t = 1 then 2996355846741 else if t = 2 then 8975854821185 else 2487540897958) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 2372661489784 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -3846153846154 else if t = 1 then 9082045315 else if t = 2 then 90627858745 else 7024530162853) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1085231461702) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -4853123826401) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3903008754661))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -552858254581 else if i = 2 then -8333333333333 else -6811590178456)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 5386408142314) else (if t = 2 then 0 else 4638551637272))

def dual : Dual := ⟨rate, mass, red, seen, -3873138359895, pack, adj, cn, eq, mix, 21307132386, 0, 0, 5143280368309, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -95024828684596 else if m = 1 then -174392807992298 else if m = 2 then -174392807992298 else if m = 3 then -23557674322381 else if m = 4 then -174392807992298 else if m = 5 then -23557674322381 else if m = 6 then -23557674322381 else -26100834734722)
def low (j : Axis) : ℤ :=
  (if j = 0 then -154223937039269 else if j = 1 then -177111968520005 else -177111968520009)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 100000000000004 else if t = 1 then 85797944485 else if t = 2 then -770433096531 else -90707298516360) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13161356449006 else if t = 2 then 17521781899532 else 16996839148354) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 21330915012290 else 53468819747851) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000000906))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 713525867516 else if e = 1 then -32619807465817 else if e = 2 then -32619807465817 else -32619807465817) else -32619807465817) else if i = 1 then (if a = 0 then (if e = 0 then 17101851313259 else if e = 1 then 46302319988002 else if e = 2 then 8535730669434 else 8535730669434) else (if e = 0 then 71711373118498 else if e = 1 then 108535730669434 else if e = 2 then 8535730669434 else 8535730669434)) else if i = 2 then (if a = 0 then (if e = 0 then 16229335714735 else if e = 1 then 51788347717749 else if e = 2 then 94947180448424 else 58814108559516) else (if e = 0 then 18554289001341 else if e = 1 then 65679704588321 else if e = 2 then -41185891440484 else 58814108559516)) else (if a = 0 then (if e = 0 then 111686689655077 else if e = 1 then 111686689655077 else if e = 2 then 111686689655077 else 11686689655077) else (if e = 0 then -21646643678256 else if e = 1 then 111686689655077 else if e = 2 then 11686689655077 else 11686689655077)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -72948652219054 else -72948652219054) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -72948652219054) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data8.points
  intervals := ⟨Loss3Data8.negative,Loss3Data8.positive,Loss3Data8.intervals⟩

theorem normalOK : caps.normalsOK shape (1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link8
