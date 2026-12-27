module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data18

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link18
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_0_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -638519203464, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 37594416038020, -5784101949116, -5921564858802, 622115366435, -1620815367110, -11664529265, 0, -2428584874267, 10135144313, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -1124398863057, -9695805878154, 435586296289, 715276095717, -171951730746, 0, 0, -5070137078990, 4276883327, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 20587848314985, -13973834429677, -2834947506005, 120106678860, -1070339135545, -59670198184, -59670198184, 1098329837639, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-1951790003167, -50000000000000, 16666666666667, -15895122021020, 3065474365197, -3333333333333, 684931506849, 1851851851852, -2387451231744, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99475077011368, -10210642425494, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99475077011368, -10210642425494, -199609089059, -357715800275, -59134817663, -58322646323, -4302879681, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99491652259808, -10211854927224, -198189073427, -357638047859, -56581734202, -58152297886, -4276883327, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99530774926746, -10212830606457, -224516158495, -358404330350, -21329332398, -58100032785, -4783484665, 0, 0⟩ else
    ⟨-100000000000000, -10259416794083, -225818893565, -412635188175, 358778653788, -35478002009, -12814596756, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2030157663509, -208373753659, -7854564409, -7873070116, 25725311730, -1532609023, -567484400, 122947917, -152868960⟩, 2889055747, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 20531012⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨104606973, 75781358, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨585472406, 136761310, 0⟩ else
    ⟨2025840644, 3048398037, 0⟩

def rate : Rate := ⟨raw, Loss3Data18.form, 6922376988180, 10210642425494, prices, 0, 246499498⟩

def mass (_j : Axis) : ℤ :=
  -16666666666667
def red (_j : Axis) : ℤ :=
  -286872752737
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -32829635531316 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -32829635531316 else if k = 1 then -32829635531316 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -2456511170764 else if t = 1 then -5387534134033 else if t = 2 then -4838499605386 else 2802002235555) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3385435381483 else if t = 2 then 9090909090909 else 20103677913690) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1160019163972 else 5843161242359) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -378262983239 else if t = 1 then -150808245205 else if t = 2 then 250200211837 else -767084793580) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -826446280992 else -1061373986568) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -826446280992 else -878008229686) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1719953193743))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -5911472208820 else if i = 1 then -769443644263 else if i = 2 then -6994636619049 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3903216733988) else (if t = 2 then 0 else -3586165125657))

def dual : Dual := ⟨rate, mass, red, seen, -503697802018, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -26635045813909 else if m = 1 then -226039042923349 else if m = 2 then -226039042923348 else if m = 3 then -72742617874216 else if m = 4 then -224308486567611 else if m = 5 then -71930821025289 else if m = 6 then -71930821025288 else -112891937718526)
def low (j : Axis) : ℤ :=
  (if j = 0 then -107430616022312 else if j = 1 then -107430616022306 else -99156518405659)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 9834837564214 else if t = 1 then 3237545594593 else if t = 2 then -698525940024 else 13803217537325) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12983261468444 else if t = 2 then 17570966582830 else 25682566237796) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 22863217151762 else 16803709667217) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 57907263559738))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 4469634424248 else if e = 1 then -28863698909085 else if e = 2 then -28863698909085 else -28863698909085) else -28863698909085) else if i = 1 then (if a = 0 then (if e = 0 then 18040303564934 else if e = 1 then 54687460172613 else if e = 2 then -8679680974656 else -8679680974656) else (if e = 0 then 24699075124212 else if e = 1 then 62136802286646 else if e = 2 then -8679680974656 else -8679680974656)) else if i = 2 then (if a = 0 then (if e = 0 then 14742028996657 else if e = 1 then 68161520502232 else if e = 2 then 123918531021428 else 42419127375071) else (if e = 0 then -7580872624929 else if e = 1 then 47202934940876 else if e = 2 then -57580872624929 else 42419127375071)) else (if a = 0 then 129036020760349 else (if e = 0 then -4297312572984 else if e = 1 then 31362041184989 else if e = 2 then 129036020760349 else 29036020760349)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -85684586917686 else -148042871594668) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -148042871594668) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data18.points
  intervals := ⟨Loss3Data18.negative,Loss3Data18.positive,Loss3Data18.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link18
