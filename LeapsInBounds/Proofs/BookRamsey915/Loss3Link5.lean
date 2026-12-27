module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data5

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link5
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 35810285890, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 35373661261302, -8516957854373, -5222496637674, 11612457711, -1539371850320, -1161245771, 0, -3322440087146, 908265100, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 2675600953326, -17153003136380, -378464439191, 20698804480, -562111491600, 0, 0, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -6764975873068, -16666666666667, 1794847295993, -50000000000000, -253111871590, 580622886, 580622886, -5286921023252, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -25123421616184, 16666666666667, -50000000000000, 2628876438983, -3333333333333, 1161245771, 1851851851852, -631765738523, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99927353161905, -10738117065938, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99927687219433, -10738075632446, -75878322811, -342338033560, -1187948944, -22238992545, -958446750, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99928465525833, -10738255033557, -72370879201, -342236223860, -29770135140, -21331355357, -630804535, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -10729590981429, -18189929668, -348613335219, -26324400777, -22833520113, -521324775, 0, 0⟩ else
    ⟨-99990795485325, -10732067461555, -16839735238, -347223953732, -25532110886, -22854587370, -580622886, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040449430995, -219006865717, -64887611, -7157529077, 1927604645, -395902951, -57733468, -19655552, -6638027⟩, 4758873756, -44682752458, 0, 0, 0, 0, 0, 0, 0, 663773643241, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 423790363⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 2589593⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 8622976, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 15136751, 548017033⟩ else
    ⟨0, 56850341, 434950615⟩

def rate : Rate := ⟨raw, Loss3Data5.form, 1168850995800, 10738117065938, prices, 327897602, 0⟩

def mass (_j : Axis) : ℤ :=
  -6851651355110
def red (_j : Axis) : ℤ :=
  4644983085
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -47495538666263 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -47495538666263 else if k = 1 then -47495538666263 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4753427271537 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -18747342018151) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3194702865568 else if t = 2 then 10000000000000 else 14001228512747) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 3621288068062 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 67124151408 else if t = 1 then -101111996828 else if t = 2 then -129760225540 else 1924393282712) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -641929700985) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -3100246344880) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -4166666666667))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 1015967032154 else if i = 2 then -5629533330895 else -8333333333333)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 4399309393919) else (if t = 2 then 0 else 3421407880431))

def dual : Dual := ⟨rate, mass, red, seen, -2504461333737, pack, adj, cn, eq, mix, 4644983085, 0, 315402268, 5517394887948, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -207781492727321 else if m = 1 then -223293390770886 else if m = 2 then -223293390770886 else if m = 3 then -89468969140496 else if m = 4 then -223293390770886 else if m = 5 then -89468969140496 else if m = 6 then -89468969140496 else 23201198627719)
def low (_j : Axis) : ℤ :=
  -200000000000556
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -1745227936608 else if t = 1 then 1242835386985 else if t = 2 then 1543641788461 else -25231974390593) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13359703467832 else if t = 2 then 18025512037376 else 18090887866075) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 22552447488542 else 44701706552208) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000000062))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -250672001230 else if e = 1 then -33584005334563 else if e = 2 then -33584005334563 else -33584005334563) else -33584005334563) else if i = 1 then (if a = 0 then (if e = 0 then 17442269618961 else if e = 1 then 53869055579829 else if e = 2 then -7764463590360 else -7764463590360) else (if e = 0 then 26824672274867 else if e = 1 then 65737339637133 else if e = 2 then -7764463590360 else -7764463590360)) else if i = 2 then (if a = 0 then (if e = 0 then 17277403740943 else if e = 1 then 64808483899828 else if e = 2 then 112615856928912 else 36843676953118) else (if e = 0 then -5680652256212 else if e = 1 then 44502325637679 else if e = 2 then -63156323046882 else 36843676953118)) else (if a = 0 then (if e = 0 then 113672846792590 else if e = 1 then 113672846792590 else if e = 2 then 113672846792590 else 13672846792590) else (if e = 0 then -19660486540743 else if e = 1 then 113672846792590 else if e = 2 then 13672846792590 else 13672846792590)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -99999999999782 else -99999999999782) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -99999999999782) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data5.points
  intervals := ⟨Loss3Data5.negative,Loss3Data5.positive,Loss3Data5.intervals⟩

theorem normalOK : caps.normalsOK shape (1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link5
