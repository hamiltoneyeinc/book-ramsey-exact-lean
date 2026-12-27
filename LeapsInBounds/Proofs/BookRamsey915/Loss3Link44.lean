module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data44

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link44
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 7. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -209516540977, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2307758372697, 88809253316123, -4507979709648, -5559367941940, 0, -1390018092789, 0, 0, -3101851851852, 2369232100, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -820912473496, -9078388222116, -778920182768, 234638422, -195065500412, -16759887, -16759887, -5592419826864, 2365951523, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 24126595304603, -9637918002526, -1249605231478, 13992226601, -311930185023, -999444757, -999444757, 1839767745795, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2235357917795, -50000000000000, 16666666666667, -14521106901227, 6754808919365, -3333333333333, 0, 1851851851852, 1395409174923, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99341770353178, -10622892879593, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99341770353178, -10622892879593, -931325726480, -458666089263, 82417492079, -28334574562, -2369232100, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99344256248900, -10622824253539, -930266120142, -458867207910, 83213217163, -28391436054, -2365951523, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99374182318014, -10624274384651, -946258380099, -459777349737, 109065089457, -28446069418, -2720519153, 0, 0⟩ else
    ⟨-99385499844342, -10628316692450, -955880349219, -461704014418, 132792943169, -27704717006, -3142239767, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -215127591697, 2189801165, -10842564640, 35271138932, -292090287, -757746629, -7188053, -201159189⟩, -50289797, -44682752458, 0, 0, 0, 0, 0, 0, 0, 917332178526, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 5102555402⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨29732279, 0, 4289128⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨327285851, 86344066, 0⟩ else
    ⟨0, 338988304, 0⟩

def rate : Rate := ⟨raw, Loss3Data44.form, 6180328951607, 10622892879593, prices, 0, 21627643⟩

def mass (_j : Axis) : ℤ :=
  -16666666666667
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -26773364649033 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -26773364649033 else if k = 1 then -26773364649033 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4231728667761 else if t = 1 then -4718098929606 else if t = 2 then -5203050722362 else 14541733032595) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4502313998458 else if t = 2 then 9090909090909 else 20166120354993) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 171143718900 else -6658142383294) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -23219483839 else if t = 1 then -219883873228 else if t = 2 then -363293824747 else -4144637342957) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -1779552948024) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else 558117611472) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7550897516534 else if i = 1 then -1649057778108 else if i = 2 then -6542537726548 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3740567975012) else (if t = 2 then 0 else -3713071743813))

def dual : Dual := ⟨rate, mass, red, seen, -6544797889818, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -27012031651970 else if m = 1 then -182086625273311 else if m = 2 then -182086625273311 else if m = 3 then -76659135641965 else if m = 4 then -180384740829527 else if m = 5 then -74781939195024 else if m = 6 then -74781939195024 else -199553778191353)
def low (j : Axis) : ℤ :=
  (if j = 0 then -95136687529113 else if j = 1 then -95227712296005 else -77995750830167)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 603706579816 else if t = 1 then 3277523433918 else if t = 2 then 5560885885620 else 55137384704303) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12060072371232 else if t = 2 then 15950203371983 else 32109039327704) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 16945139388614 else -4793886899102) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -96022080544280))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 1466615786839 else if e = 1 then -31866717546494 else if e = 2 then -31866717546494 else -31866717546494) else -31866717546494) else if i = 1 then (if a = 0 then (if e = 0 then 16409362275538 else if e = 1 then 38852373250475 else if e = 2 then 5971124909016 else 5971124909016) else (if e = 0 then 76968145249779 else if e = 1 then 105971124909016 else if e = 2 then 5971124909016 else 5971124909016)) else if i = 2 then (if a = 0 then (if e = 0 then 14749067673090 else if e = 1 then 42283440285363 else if e = 2 then 69848154486598 else 41113621452809) else (if e = 0 then -8886378547191 else if e = 1 then 25238304338346 else if e = 2 then -58886378547191 else 41113621452809)) else (if a = 0 then 100148740603044 else (if e = 0 then 8596621122118 else if e = 1 then 10997819260016 else if e = 2 then 100148740603044 else 148740603044)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -80131799413288 else -115891069679000) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -115891069679000) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data44.points
  intervals := ⟨Loss3Data44.negative,Loss3Data44.positive,Loss3Data44.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link44
