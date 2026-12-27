module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data7

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link7
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_1, branch 2. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -43503463814, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 81761661418536, -21236480452418, -5944089380547, 17301962855086, -1477421448805, -3031856311, 0, -2177231991485, 872213723, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 25833808292407, -25000000000000, -1947814648387, 17273357838620, -476932195889, -4394989827, -2197494914, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, 5450154282646, 7915657492200, -50000000000000, 2004299881348, 2614675612, 417180699, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -2241746512233, 16666666666667, -50000000000000, 16666666666667, -3333333333333, 3031856311, 706643756190, 1303427950397, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99503967263460, -10677397417769, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99506419028218, -10677701512622, -18040255260, -329775519454, -66152470598, -15159281556, 643714432, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99507451068538, -10676965317914, -31517129957, -327518030027, -115403219993, -13184969482, 1098747457, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -10738255033557, -285086967387, -365974259198, 110228001438, -19379263731, -2043743592, 0, 0⟩ else
    ⟨-100000000000000, -10733305709771, 416838844124, -283561226534, -3026817780, -28568385203, -1780314215, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -219148061909, 3451900805, -6352117252, -2241268882, -314785838, 31663971, -31711226, 13249921⟩, -188071629, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨82587835, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 19005928, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 0, 27006241⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨82587835, 0, 0⟩ else
    ⟨696494343, 3494268250, 0⟩

def rate : Rate := ⟨raw, Loss3Data7.form, 268543523984, 10677397417769, prices, 768436012, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -14657362832200 else if j = 1 then -18891365309327 else -18891365309327)
def red (j : Axis) : ℤ :=
  (if j = 0 then -4234002477127 else if j = 1 then 0 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -43749806067217 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -43749806067217 else if k = 1 then -45866807305780 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -256142940417 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -23823474488729) else if i = 1 then (if t = 0 then 0 else if t = 1 then 2946901259508 else if t = 2 then 9154889625385 else 7119933772160) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 2931063722726 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -2165918596111 else if t = 1 then -37660997065 else if t = 2 then -2858226013 else 3129972776117) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1220411872603) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -3049391638649) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3476477878651))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -242607639803 else if i = 2 then -8333333333333 else -6021040243716)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 5544190605207) else (if t = 2 then 0 else 4812255624291))

def dual : Dual := ⟨rate, mass, red, seen, -4133192694220, pack, adj, cn, eq, mix, 14242513719, 0, 0, 1622597917867, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -140820036647865 else if m = 1 then -172140063997386 else if m = 2 then -172140063997386 else if m = 3 then -25146440671584 else if m = 4 then -172140063997386 else if m = 5 then -25146440671584 else if m = 6 then -25146440671584 else -67874771653570)
def low (j : Axis) : ℤ :=
  (if j = 0 then -157864697717310 else if j = 1 then -170566705148688 else -170566705148688)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 56313883498886 else if t = 1 then 576599889473 else if t = 2 then 211170793429 else -40428625306635) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13111901861792 else if t = 2 then 17607351840074 else 20725063258517) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 21871013123406 else 34501604891683) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000000844))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 304524246698 else if e = 1 then -33028809086635 else if e = 2 then -33028809086635 else -33028809086635) else -33028809086635) else if i = 1 then (if a = 0 then (if e = 0 then 17009674352871 else if e = 1 then 46441470508365 else if e = 2 then 9286645334340 else 9286645334340) else (if e = 0 then 73647382787221 else if e = 1 then 109286645334340 else if e = 2 then 9286645334340 else 9286645334340)) else if i = 2 then (if a = 0 then (if e = 0 then 16682763773340 else if e = 1 then 53610422676444 else if e = 2 then 94697061485709 else 58284519776347) else (if e = 0 then 18055230220912 else if e = 1 then 63392811836520 else if e = 2 then -41715480223653 else 58284519776347)) else (if a = 0 then (if e = 0 then 102877491110152 else if e = 1 then 102877491110152 else if e = 2 then 102877491110152 else 2877491110152) else (if e = 0 then -30455842223181 else if e = 1 then 102877491110152 else if e = 2 then 2877491110152 else 2877491110152)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -65755508649022 else -65755508649022) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -65755508649022) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data7.points
  intervals := ⟨Loss3Data7.negative,Loss3Data7.positive,Loss3Data7.intervals⟩

theorem normalOK : caps.normalsOK shape (1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link7
