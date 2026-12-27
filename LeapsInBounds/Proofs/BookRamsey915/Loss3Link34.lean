module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data34

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link34
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 6. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-3051675167139, 0, 0, 0, 0, 1127793573352, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1979012119547, 70977693531793, -2693102931289, -5158068997188, 393062322478, -1262323484437, -18752213101, 0, -1150217785706, 15935561022, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 22622711844378, -4168611693601, -1764919310027, 318862516276, -391027287961, -22775894020, -22775894020, 2937926846895, 6588301356, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 9178725817992, -16666666666667, -944602083490, 644562407115, -217867101230, 9376106551, 9376106551, -1234239666048, 0, 1521727796, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -50000000000000, -6510368707906, 426948851652, 18752213101, -516448880961, -3502195923295, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98996518092794, -1442374023119, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99010709871600, -1444134243747, 511676433744, -84093990932, -385867965830, -106282329547, -6559454471, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99038083575766, -1445991824898, 503930881710, -85864705524, -377037819507, -106072528985, -6588301356, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99147282048676, -1453790679725, 440158557145, -87954648092, -289514546459, -105450828464, -7854378755, 0, 0⟩ else
    ⟨-99010998855496, -1440577959528, 526695199911, -90851583070, -245718310749, -105464308870, -9376106551, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -28143354985, 25077596142, -2453953049, -20198827306, -2125194367, 30055840, 9505333, 108930786⟩, -522989430, -44682752458, 0, 0, 0, 0, 0, 0, 0, -374892045424, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨7580392684, 0, 3959351804⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 110013789, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨190722402, 226112611, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨903340954, 713541038, 0⟩ else
    ⟨0, 0, 112253974⟩

def rate : Rate := ⟨raw, Loss3Data34.form, 37737601206368, 1442374023119, prices, 0, 82910379⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -1101745470468
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -42473674418849 else -42473674418849) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -42473674418849) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 2353508645747 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 2127347953244 else if t = 1 then -2039718065329 else if t = 2 then -6666666666667 else -50688611707686) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4455323369447 else if t = 2 then 9090909090909 else 7436902267163) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 820407286793 else 28456625922852) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 184865442779 else if t = 1 then -279758636097 else if t = 2 then -730366567993 else 7171787581530) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 458622834140) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6475173585760) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -1170550491231 else if i = 2 then 7142857142857 else 7692307692308)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2402725752833) else (if t = 2 then 0 else 1563166415996))

def dual : Dual := ⟨rate, mass, red, seen, 7526325581151, pack, adj, cn, eq, mix, 75008852405, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -123683665040102 else if m = 1 then -193486869917773 else if m = 2 then -193486869917773 else if m = 3 then -103322221715990 else if m = 4 then -193486869917773 else if m = 5 then -103322221715990 else if m = 6 then -103322221715990 else -242657870348230)
def low (_j : Axis) : ℤ :=
  -57876906863823
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4806501512254 else if t = 1 then 1381275122559 else if t = 2 then 4983591090503 else -99999999999996) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12251510004254 else if t = 2 then 15831348513673 else 2085082691467) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 14683773859236 else 87544906452382) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -7894555013464 else if e = 1 then -41227888346797 else if e = 2 then -38874379701050 else -41227888346797) else -41227888346797) else if i = 1 then (if a = 0 then (if e = 0 then 7982366687769 else if e = 1 then 31437437024078 else if e = 2 then 4524552006429 else 2171043360682) else (if e = 0 then 69519793509056 else if e = 1 then 86325257177465 else if e = 2 then 2171043360682 else 2171043360682)) else if i = 2 then (if a = 0 then (if e = 0 then 1179413313935 else if e = 1 then 20304386558401 else if e = 2 then 41782868448614 else 32225926094692) else (if e = 0 then 30604425125147 else if e = 1 then 43529844816145 else if e = 2 then -67774073905308 else 32225926094692)) else (if a = 0 then (if e = 0 then 85780709884104 else if e = 1 then 85780709884104 else if e = 2 then 88134218529851 else -14219290115896) else (if e = 0 then 18883603294518 else if e = 1 then 57125735148501 else if e = 2 then -14219290115896 else -14219290115896)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -171061546568808 else -171061546568808) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -171061546568808) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data34.points
  intervals := ⟨Loss3Data34.negative,Loss3Data34.positive,Loss3Data34.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link34
