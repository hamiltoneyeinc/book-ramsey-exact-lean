module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data31

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link31
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 3. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 267840772176, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1557656242847, 100000000000000, -830997440400, -6579975230344, 512095004822, -1171889966710, -51209500482, 0, -749427818522, 41955284347, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 26089038588775, -11011806059, -4031725241035, 536124098520, -482074038684, -38294578466, -38294578466, 3227713293608, 17007436693, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -9633851266132, -16666666666667, -3605805756673, 1112245100359, -425034644068, 25604750241, 25604750241, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨1292427144278, -23356556609002, 16666666666667, -24122189686697, 626898729203, -3333333333333, 51209500482, -917238848145, -190321339736, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-84317547142989, -3871038934446, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-84317547142989, -3871038934446, 1916487795697, 49005648487, -982168781448, -256047502411, -16350534105, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-84361023434155, -3868301843160, 1900272314065, 50356211238, -928896265177, -256036486475, -17007436693, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-86212979849702, -3930131679614, 371203217924, 81792353853, 358124713580, -218108001089, -39098631031, 0, 0⟩ else
    ⟨-100000000000000, -5707955990543, 2584213950584, -174048120052, 823279471656, -65422246301, -39098631031, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1859679549137, -61771240359, 165667620135, -8432403656, -29200342019, -6095529201, -797931246, 590157234, 490548062⟩, -9237464794, -44682752458, 0, 0, 0, 0, 0, 0, 0, -1019782305653, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 52765509804⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨329361426, 0, 171068205⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨21830729981, 3693296573, 0⟩ else
    ⟨13420139880, 114807316006, 0⟩

def rate : Rate := ⟨raw, Loss3Data31.form, 25017216882586, 3871038934446, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -1542424120646
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -48894912197277 else -48894912197277) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -48894912197277) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 3585859143848 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -6301005388342 else if t = 1 then -5832538859423 else if t = 2 then -6666666666667 else -49753185811927) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4514945175241 else if t = 2 then 9090909090909 else 7006662373207) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1424631817016 else 31781233705308) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 390635860277 else if t = 1 then -228861311817 else if t = 2 then -834342336931 else 7568688874380) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 590618494950) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6866932419146) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -2980897307326 else if i = 2 then 7142857142857 else 5676017785470)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2259264944982) else (if t = 2 then 0 else 5807080903210))

def dual : Dual := ⟨rate, mass, red, seen, 1105087802723, pack, adj, cn, eq, mix, 250505451278, 7785449621, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -220311580083367 else if m = 1 then -169259008351873 else if m = 2 then -169259008351873 else if m = 3 then -118488912142168 else if m = 4 then -169259008351873 else if m = 5 then -118488912142168 else if m = 6 then -118488912142168 else -380034957132935)
def low (_j : Axis) : ℤ :=
  -84528770765823
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -10156532367202 else if t = 1 then 2439515509269 else if t = 2 then 9775087291399 else -99999999999996) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11889775933320 else if t = 2 then 15651707944213 else 359763178171) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 15412147865034 else 94488282353770) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -1874885405232 else if e = 1 then -35208218738565 else if e = 2 then -31622359594717 else -35208218738565) else -35208218738565) else if i = 1 then (if a = 0 then (if e = 0 then 14892730158315 else if e = 1 then 16287313238408 else if e = 2 then 13832856359431 else 10246997215583) else (if e = 0 then 88003020678161 else if e = 1 then 89083423722344 else if e = 2 then 10246997215583 else 10246997215583)) else if i = 2 then (if a = 0 then (if e = 0 then 17208862506684 else if e = 1 then 205181679300 else if e = 2 then -13337207198176 else 27170362618806) else (if e = 0 then 15625770494576 else if e = 1 then -189057661053 else if e = 2 then -72829637381194 else 27170362618806)) else (if a = 0 then (if e = 0 then 39988347621884 else if e = 1 then 39988347621884 else if e = 2 then 43574206765732 else -60011652378116) else (if e = 0 then -27813782292657 else if e = 1 then -14537169766000 else if e = 2 then -60011652378116 else -60011652378116)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -157735614620842 else -157735614620842) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -157735614620842) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data31.points
  intervals := ⟨Loss3Data31.negative,Loss3Data31.positive,Loss3Data31.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link31
