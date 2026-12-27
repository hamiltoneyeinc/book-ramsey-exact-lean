module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data39

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link39
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 2. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -534006102770, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 26709640677636, -5128131049966, -6034865464311, 0, -1546850352668, 0, 0, -3101851851852, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -6045866292252, -10364168573971, -1260648591244, 202801624, -391415635161, -14485830, -14485830, -5367357913963, 641556, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 22918591120840, -16666666666667, 854769186696, 32945664105, 101643598625, -2353261722, -2353261722, -328632284600, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2621088938607, -50000000000000, 16666666666667, -14990522998150, 8702985146031, -3333333333333, 0, 1851851851852, 2247497955382, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99515251837280, -7262265205133, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99515251837280, -7262265205133, -2074803105988, -527759646080, 28400332762, -50049053119, -4066757417, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99526584203958, -7261855042681, -2078375765260, -527933476044, 32815020422, -50003757396, -4067398973, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99587706691414, -7266417060923, -2117655887451, -528665834596, 80585065133, -49284013237, -4799859328, 0, 0⟩ else
    ⟨-100000000000000, -7311565530661, -2140143694189, -578078946231, 445650671000, -28006320541, -12481364846, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2038254188291, -147300262180, -25185092143, -10986611000, 34463921923, -1460647385, -797931246, 108988236, -163739051⟩, 791803980, -44682752458, 0, 0, 0, 0, 0, 0, 0, 1055519292160, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 2784522395⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨123468183, 0, 25635153⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨599700259, 259490987, 0⟩ else
    ⟨1342527510, 3081270345, 0⟩

def rate : Rate := ⟨raw, Loss3Data39.form, 17795820647437, 7262265205133, prices, 0, 185882960⟩

def mass (_j : Axis) : ℤ :=
  -15607195461382
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -24960551008886 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -24960551008886 else if k = 1 then -24960551008886 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -3217666007264 else if t = 1 then -5660704578807 else if t = 2 then -4022189252742 else -11958049894816) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3089575323715 else if t = 2 then 9090909090909 else 12396019563630) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1741962989349 else 8238080836433) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -226032015939 else if t = 1 then -179784636805 else if t = 2 then -80282819802 else 1934094190830) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -589090989383) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2613767231565) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7472205659903 else if i = 1 then -1466392749803 else if i = 2 then -6048687469292 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3515506062111) else (if t = 2 then 0 else -1579504425670))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 0, 0, 2033378709, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -34728167832466 else if m = 1 then -219774191290252 else if m = 2 then -219774191290252 else if m = 3 then -95047028638908 else if m = 4 then -217706976789858 else if m = 5 then -93082379329055 else if m = 6 then -93082379329055 else -19393259244118)
def low (j : Axis) : ℤ :=
  (if j = 0 then -164141750419234 else if j = 1 then -164378444365918 else -170388996190920)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 5876832414414 else if t = 1 then 3405212484007 else if t = 2 then 3179701068508 else -21939187864162) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12687401410898 else if t = 2 then 16970232680997 else 16763330732882) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 18515940467244 else 36030225237269) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99426068511578))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 3738042719390 else if e = 1 then -29595290613943 else if e = 2 then -29595290613943 else -29595290613943) else -29595290613943) else if i = 1 then (if a = 0 then (if e = 0 then 17528277565675 else if e = 1 then 38914990493504 else if e = 2 then -6591397096491 else -6591397096491) else (if e = 0 then 16217594998190 else if e = 1 then 45977090250466 else if e = 2 then -6591397096491 else -6591397096491)) else if i = 2 then (if a = 0 then (if e = 0 then 16207876499453 else if e = 1 then 40443302038116 else if e = 2 then 64926263181512 else 34984323787196) else (if e = 0 then -15015676212804 else if e = 1 then 17755748443787 else if e = 2 then -65015676212804 else 34984323787196)) else (if a = 0 then 144115318817353 else (if e = 0 then 10781985484020 else if e = 1 then 23759882177050 else if e = 2 then 144115318817353 else 44115318817353)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -72369709472874 else -107754571155174) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -107754571155174) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data39.points
  intervals := ⟨Loss3Data39.negative,Loss3Data39.positive,Loss3Data39.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link39
