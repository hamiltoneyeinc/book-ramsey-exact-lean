module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data35

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link35
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 7. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -39859232066, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 39442428525501, -2063971525463, -6655470635926, 6211910978, -1520580990953, -621191098, 0, -1886518016449, 4065068780, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 31803364756401, -4263477594797, -2370526491886, 6951983552, -444436443015, -496570254, -496570254, 2084122346417, 3781988863, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 14141743885475, -16666666666667, 124365790325, -3355197177, 182891403410, 310595549, 310595549, -2593964586925, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -19805187388093, 16666666666667, -50000000000000, -1344489145481, -3333333333333, 621191098, 219851349782, -1135021280991, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99143732753402, -7569763871009, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99143732753402, -7569763871009, -2291966386175, -561028066284, -1979253257, -52241602277, -3754473231, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99145932742042, -7569627474292, -2290548097041, -561396189448, 455479564, -52388778199, -3781988863, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99988373278663, -7607498008227, -2998193329478, -552206770071, 635474193311, -33775690429, -14705654410, 0, 0⟩ else
    ⟨-100000000000000, -7618880739898, -2160857964860, -663077113116, 596231670624, -17152037429, -16475596736, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2025344338648, -154236560974, -33720669939, -10684334334, 34719771733, -2009614649, -797931246, 180079252, -152908430⟩, -2872405196, -44682752458, 0, 0, 0, 0, 0, 0, 0, 1110874692808, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 760773956⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨16927540, 0, 8524795⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨8313985291, 2358383576, 0⟩ else
    ⟨7080961403, 3069804306, 0⟩

def rate : Rate := ⟨raw, Loss3Data35.form, 16608008627620, 7569763871009, prices, 44105500, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -150753409537
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -48370380789183 else -48370380789183) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -48370380789183) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 395892073101 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -3019584954392 else if t = 1 then -6981998486557 else if t = 2 then -6666666666667 else -46678879850660) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3119539428103 else if t = 2 then 9090909090909 else 7147932686781) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1425915117352 else 27350683104720) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -265648226513 else if t = 1 then -310843351818 else if t = 2 then -342022330144 else 7692307692308) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 334612759859) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6435940653679) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -1389514238429 else if i = 2 then 7142857142857 else 7062346329317)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2303352505101) else (if t = 2 then 0 else 2208032992651))

def dual : Dual := ⟨rate, mass, red, seen, 1629619210817, pack, adj, cn, eq, mix, 47192627013, 10576518359, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -175300022588859 else if m = 1 then -195432772056479 else if m = 2 then -195432772056479 else if m = 3 then -101895463738070 else if m = 4 then -195432772056479 else if m = 5 then -101895463738070 else if m = 6 then -101895463738070 else -287795977348773)
def low (_j : Axis) : ℤ :=
  -85991461931731
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 6906853889338 else if t = 1 then 4120682037769 else if t = 2 then 4605727220136 else -99760844607606) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13284540030400 else if t = 2 then 16971196849845 else 4466559878371) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 15111047100308 else 85837572013973) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 279014624462 else if e = 1 then -33054318708871 else if e = 2 then -32658426635770 else -33054318708871) else -33054318708871) else if i = 1 then (if a = 0 then (if e = 0 then 17333087535052 else if e = 1 then 34611781903053 else if e = 2 then 1918301387727 else 1522409314626) else (if e = 0 then 31047329486287 else if e = 1 then 46705580171968 else if e = 2 then 1522409314626 else 1522409314626)) else if i = 2 then (if a = 0 then (if e = 0 then 16538773689846 else if e = 1 then 23365189175230 else if e = 2 then 30418272439967 else 32701512087342) else (if e = 0 then 24347639176541 else if e = 1 then 29836766741684 else if e = 2 then -67298487912658 else 32701512087342)) else (if a = 0 then (if e = 0 then 70734674217179 else if e = 1 then 70734674217179 else if e = 2 then 71130566290280 else -29265325782821) else (if e = 0 then 4068007550512 else if e = 1 then 29779457957704 else if e = 2 then -29265325782821 else -29265325782821)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -157004269031080 else -157004269031080) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -157004269031080) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data35.points
  intervals := ⟨Loss3Data35.negative,Loss3Data35.positive,Loss3Data35.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link35
