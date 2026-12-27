module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data28

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link28
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-1148427748165, 0, 0, 0, 0, 833211268974, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2278274221223, 100000000000000, -2511085197470, -5850222994290, 0, -1348017083361, 0, 0, -2085712261019, 2429863838, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 39393110069558, -5058679406519, -1544674761205, 139776714, -271689705562, -9984051, -9984051, 1866307209362, 2473157892, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 12007004277863, -16666666666667, -322610113514, 1234993470, 33746807787, 0, 0, -3342023813472, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -22606255084989, 16666666666667, -50000000000000, -686396547637, -3333333333333, 0, 419045594353, -888761575368, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99972566560683, -10737417968880, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99972566560683, -10737417968880, -134924508945, -353228432839, 48100305035, -29767811174, -2429863838, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99976328727593, -10737105465112, -135192073336, -353348241451, 52113664954, -29854883387, -2473157892, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -10738255033557, -148065885385, -353845929575, 70749508391, -29824211125, -2733948736, 0, 0⟩ else
    ⟨-99980842999741, -10738216668517, -144489164197, -353936720200, 71502390980, -29785232419, -2794665623, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040464726365, -219105147522, -2461227746, -7239599944, 1241266747, -595390863, -56002165, -2843450, 3160821⟩, -2338155300, -44682752458, 0, 0, 0, 0, 0, 0, 0, 706456865679, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 79108769⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨19117004, 0, 19531486⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨318224698, 52316542, 0⟩ else
    ⟨28260357, 49918727, 0⟩

def rate : Rate := ⟨raw, Loss3Data28.form, 2230532898029, 10737417968880, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -58185217160
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49193045947966 else -49193045947966) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49193045947966) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 158031831552 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1257855988687 else if t = 1 then -2773726149284 else if t = 2 then -6666666666667 else -49736676791923) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4498835663469 else if t = 2 then 9090909090909 else 7261380384530) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 47833907354 else 26429533154944) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -21885648105 else if t = 1 then -337793079934 else if t = 2 then -639684364783 else 7307748645089) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 430747415296) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6427486636751) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -1183732475906 else if i = 2 then 7142857142857 else 4633014724666)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2285352803715) else (if t = 2 then 0 else 2880275930616))

def dual : Dual := ⟨rate, mass, red, seen, 806954052034, pack, adj, cn, eq, mix, 20830698616, 190828296, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -105402080717057 else if m = 1 then -156675535791337 else if m = 2 then -156675535791337 else if m = 3 then -81460828765626 else if m = 4 then -156675535791337 else if m = 5 then -81460828765626 else if m = 6 then -81460828765626 else -271656810822889)
def low (_j : Axis) : ℤ :=
  -88702643276141
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 569026850730 else if t = 1 then 2724887501194 else if t = 2 then 4983051666285 else -99999999999999) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12594284399924 else if t = 2 then 15935447744573 else 2431828280694) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 13729073200046 else 85096220459763) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -5832478882818 else if e = 1 then -39165812216151 else if e = 2 then -39007780384599 else -39165812216151) else -39165812216151) else if i = 1 then (if a = 0 then (if e = 0 then 16113201599509 else if e = 1 then 35554201777465 else if e = 2 then 14599519900640 else 14441488069088) else (if e = 0 then 90731357865795 else if e = 1 then 109361097113027 else if e = 2 then 14441488069088 else 14441488069088)) else if i = 2 then (if a = 0 then (if e = 0 then 15276822669501 else if e = 1 then 24037727599287 else if e = 2 then 32953611107896 else 39513057077730) else (if e = 0 then 33092810954528 else if e = 1 then 41167439145288 else if e = 2 then -60486942922270 else 39513057077730)) else (if a = 0 then (if e = 0 then 76114396392115 else if e = 1 then 76114396392115 else if e = 2 then 76272428223667 else -23885603607885) else (if e = 0 then 1072459132036 else if e = 1 then 28743132942975 else if e = 2 then -23885603607885 else -23885603607885)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -155648678366200 else -155648678366200) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -155648678366200) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data28.points
  intervals := ⟨Loss3Data28.negative,Loss3Data28.positive,Loss3Data28.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link28
