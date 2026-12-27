module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data12

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link12
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 3. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-66163109021, 0, 0, 0, 0, 787135409255, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4001876269182, 44675907203563, -7719792087069, -5124520834989, 71013708962, -1471832922455, -6203298587, 0, -3322440087146, 3032478135, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -4115065609118, -15276547349597, -3457187212890, 70002364276, -1240702061762, -5000168877, -5000168877, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -29540732478932, -9475081981347, -9791068735260, -8447476776, -3030303030303, -4224406777, 10427705364, -4166666666667, 0, 2756022443, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -50000000000000, 4600509737399, -1351369085493, 6203298587, 1851851851852, 70990493440, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99977521771548, -10736326967487, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99977521771548, -10736326967487, 36696696691, -329129325392, 54081429198, -31016492936, -2773877047, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99986917898373, -10735670593936, 32545463044, -328811303084, 60128291539, -31077405036, -2843048206, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -10738255033557, 20951422888, -329663908484, 78318475146, -30632217293, -3148509525, 0, 0⟩ else
    ⟨-99984187189083, -10737153685941, 34640503284, -330707780905, 79234077850, -30501950206, -3248368830, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040539213458, -219086186331, 1030904270, -6751723144, 1206775245, -623348977, -60545491, -281920, 3229335⟩, 3892558490, -44682752458, 0, 0, 0, 0, 0, 0, 0, 537618553125, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 68989829⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 15907423, 56930770⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 147376981, 26872852⟩ else
    ⟨0, 51669903, 0⟩

def rate : Rate := ⟨raw, Loss3Data12.form, 1300334914925, 10736326967487, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -592537409659
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -45994058631610 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -45994058631610 else if k = 1 then -45994058631610 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 176003932345 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5425332499217 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -20543576260141) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3270496971885 else if t = 2 then 12500000000000 else 28313170249160) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 9010011278344 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1098299121648 else if t = 1 then 249815707230 else if t = 2 then -449082583729 else 1363257674229) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1367590918634) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 168425721950 else if i = 2 then -6300443222714 else -7473170835187)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 4404351446735) else (if t = 2 then 0 else 2218986574726))

def dual : Dual := ⟨rate, mass, red, seen, -4005941368390, pack, adj, cn, eq, mix, 24813194349, 146719536, 1421524103, 7722068360775, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -159404411338478 else if m = 1 then -266381761650028 else if m = 2 then -266381761650028 else if m = 3 then -113233256114452 else if m = 4 then -266381761650028 else if m = 5 then -113233256114452 else if m = 6 then -113233256114452 else -250278760107004)
def low (_j : Axis) : ℤ :=
  -143893249585326
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -28555777162844 else if t = 1 then -4821875012500 else if t = 2 then 2689531951457 else -22445162220507) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13089547756298 else if t = 2 then 19112537466240 else 32728893986143) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 27981172049642 else 84624032940356) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -59829905016130))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -5509947864785 else if e = 1 then -38843281198118 else if e = 2 then -38667277265773 else -38843281198118) else -38843281198118) else if i = 1 then (if a = 0 then (if e = 0 then 13005568628173 else if e = 1 then 46136606159373 else if e = 2 then -21951249951423 else -22127253883768) else (if e = 0 then 40217669390029 else if e = 1 then 77872746116232 else if e = 2 then -22127253883768 else -22127253883768)) else if i = 2 then (if a = 0 then (if e = 0 then 14140017163010 else if e = 1 then 53977240170743 else if e = 2 then 93988119598242 else 28922247961474) else (if e = 0 then -9252924324623 else if e = 1 then 35257217044206 else if e = 2 then -71077752038526 else 28922247961474)) else (if a = 0 then (if e = 0 then 83240413297384 else if e = 1 then 83240413297384 else if e = 2 then 83416417229729 else -16759586702616) else (if e = 0 then -50092920035949 else if e = 1 then 83240413297384 else if e = 2 then -16759586702616 else -16759586702616)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -121958410422894 else -121958410422894) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -121958410422894) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data12.points
  intervals := ⟨Loss3Data12.negative,Loss3Data12.positive,Loss3Data12.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link12
