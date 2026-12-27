module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data4

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link4
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_0, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 168211315551, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨3558593854947, 60824290112304, -7998587439703, -4712836684843, 53828251626, -1435995037781, -5382825163, 0, -1982714870118, 2758433276, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -74437827747, -16168330341568, -223941302141, 699207396059, -571557058675, 0, 0, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -9248367135569, -16666666666667, 2855344023229, -100000000000000, -62213006484, 2691412581, 2691412581, -5555555555556, 0, 3709483238, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -50000000000000, 1452856860287, -1189052820850, 6078594701, 1851851851852, -2043452907450, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99962236681997, -10734504300602, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99962382628639, -10734486198693, -117557237835, -349588880529, 37269672243, -26914125813, -1979007981, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99965118229888, -10734861701891, -116388387511, -349603698029, 32828082507, -26783839985, -1911987286, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99980315693180, -10732663213087, -104934914172, -351086946717, 34726573805, -27149944019, -1904139196, 0, 0⟩ else
    ⟨-100000000000000, -10738255033557, -76623233478, -345148285834, 51098076993, -28650334991, -2343527812, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040725354510, -218987211478, -1485885598, -7245478367, 2211618966, -507563271, -69394155, -9510851, -5638886⟩, 5254770905, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 258183636⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 1131369⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 22337581, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 12539702, 127607672⟩ else
    ⟨0, 263579854, 29159045⟩

def rate : Rate := ⟨raw, Loss3Data4.form, 1812169560167, 10734504300602, prices, 19659417, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -1325890848487
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49751874526927 else -49751874526927) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49751874526927) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -6339138966153 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -17700244996960) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3570427847422 else if t = 2 then 10000000000000 else 13435953546787) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 3696852604666 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 166492545675 else if t = 1 then -49186374155 else if t = 2 then -341601872998 else 1397211407287) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -770163071813) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -2872491131627) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3799247367869))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 2941176470588 else if i = 2 then -6703456790958 else -8333333333333)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 130863018266) else if i = 2 then (if t = 2 then 0 else 4404226742849) else (if t = 2 then 0 else 3620937132721))

def dual : Dual := ⟨rate, mass, red, seen, 248125473073, pack, adj, cn, eq, mix, 18748222497, 0, 955993643, 50000000000000, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -214268027426753 else if m = 1 then -219959657894379 else if m = 2 then -219959657894379 else if m = 3 then -82198829746275 else if m = 4 then -219959657894379 else if m = 5 then -82198829746275 else if m = 6 then -82198829746275 else 50706078255916)
def low (_j : Axis) : ℤ :=
  -113828585074676
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4328806187550 else if t = 1 then 303000232913 else if t = 2 then 3767979086770 else -19173016188036) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12946196217602 else if t = 2 then 17630895921372 else 18778794637533) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 22628012024950 else 41125692946369) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999999946))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -1177479208857 else if e = 1 then -34510812542190 else if e = 2 then -34510812542190 else -34510812542190) else -34510812542190) else if i = 1 then (if a = 0 then (if e = 0 then 12430070906167 else if e = 1 then 48257063293167 else if e = 2 then -6653219298534 else -6653219298534) else (if e = 0 then 56498267606543 else if e = 1 then 93346780701466 else if e = 2 then -6653219298534 else -6653219298534)) else if i = 2 then (if a = 0 then (if e = 0 then 8794607139120 else if e = 1 then 62344977744928 else if e = 2 then 117955771156425 else 39267056750997) else (if e = 0 then 147857313140 else if e = 1 then 55862449364696 else if e = 2 then -60732943249003 else 39267056750997)) else (if a = 0 then (if e = 0 then 125301481133004 else if e = 1 then 125301481133004 else if e = 2 then 125301481133004 else 25301481133004) else (if e = 0 then -8031852200329 else if e = 1 then 125301481133004 else if e = 2 then 25301481133004 else 25301481133004)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -119495144190450 else -119495144190450) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -119495144190450) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (0)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data4.points
  intervals := ⟨Loss3Data4.negative,Loss3Data4.positive,Loss3Data4.intervals⟩

theorem normalOK : caps.normalsOK shape (0) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (0) lines = true := by decide +kernel

theorem graph : caps.Checked shape (0) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link4
