module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data36

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link36
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 8. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 183952957608, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2063807917915, 100000000000000, -1467562442359, -7004710534557, 190330462685, -1292405940923, -19033046269, 0, -2134144966025, 16575256478, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -7903610383778, -2453697191812, -3306342375791, 200097380372, -343578100588, -14292670027, -14292670027, -4872516897569, 6643747728, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -1106653155251, -16666666666667, -2289378474825, 349436447496, -103203187890, 9516523134, 9516523134, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-56841365440, -34817046018380, 16666666666667, -18399575501743, -23601711637, -3333333333333, 19033046269, 467478299359, -1105744318146, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-96594561138944, -5971482657891, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-96595023908179, -5971425260156, -2178096856403, -509262812958, -293090173194, -112614788242, -7058733344, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-96617477688134, -5974325020581, -2177574010230, -509477436859, -317433354175, -111625392163, -6643747728, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99400074457322, -6069410199172, -4415172770403, -465101004617, 1588090008357, -57051261216, -39098631031, 0, 0⟩ else
    ⟨-100000000000000, -6274495942393, -1924432616413, -759870582785, 1286725902934, -11087520103, -39098631031, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1994551126883, -118985312073, -12506581268, -10205712495, 18569490789, -4145993096, -797931246, 405842066, 58546942⟩, -9145129838, -44682752458, 0, 0, 0, 0, 0, 0, 0, 675930793082, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 8825147894⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 3587358⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 177647668, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨31014961797, 6120471330, 0⟩ else
    ⟨14806065458, 18938330281, 0⟩

def rate : Rate := ⟨raw, Loss3Data36.form, 20814007101989, 5971482657891, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -907408123069
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49050171742928 else -49050171742928) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49050171742928) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 1967080616285 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4897339678913 else if t = 1 then -5636857679777 else if t = 2 then -6666666666667 else -48940119301496) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4490857397023 else if t = 2 then 9090909090909 else 6947149551492) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 508679579754 else 28773380340841) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 109902718391 else if t = 1 then -302117631105 else if t = 2 then -700121833622 else 7607406327258) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 520193315761) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6704802904495) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -2445949484592 else if i = 2 then -5961305317786 else 6074015364548)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else 4424071644479) else (if t = 2 then 0 else 4638777353511))

def dual : Dual := ⟨rate, mass, red, seen, 949828257072, pack, adj, cn, eq, mix, 76132185074, 29582107897, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -193338324135687 else if m = 1 then -166849994355673 else if m = 2 then -166849994355673 else if m = 3 then -107482454958081 else if m = 4 then -166849994355673 else if m = 5 then -107482454958081 else if m = 6 then -107482454958081 else -354498293256999)
def low (_j : Axis) : ℤ :=
  -86702404400740
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -2857470678166 else if t = 1 then 3559623289151 else if t = 2 then 8365772006655 else -99999999999998) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12371839830172 else if t = 2 then 15856779964873 else 1354723440551) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 14304180360254 else 90262297210019) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -1287670703256 else if e = 1 then -34621004036589 else if e = 2 then -32653923420304 else -34621004036589) else -34621004036589) else if i = 1 then (if a = 0 then (if e = 0 then 15713508253129 else if e = 1 then 25525759887267 else if e = 2 then 13017082497473 else 11050001881188) else (if e = 0 then 86293458299351 else if e = 1 then 95834893244262 else if e = 2 then 11050001881188 else 11050001881188)) else if i = 2 then (if a = 0 then (if e = 0 then 15890644407592 else if e = 1 then 29624887430650 else if e = 2 then 44852897343647 else 30839181680373) else (if e = 0 then -19160818319627 else if e = 1 then -5240598875350 else if e = 2 then -69160818319627 else 30839181680373)) else (if a = 0 then (if e = 0 then 48500568914067 else if e = 1 then 48500568914067 else if e = 2 then 50467649530352 else -51499431085933) else (if e = 0 then -18166097752600 else if e = 1 then -1038877231358 else if e = 2 then -51499431085933 else -51499431085933)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -156648797800112 else -156648797800112) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -156648797800112) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data36.points
  intervals := ⟨Loss3Data36.negative,Loss3Data36.positive,Loss3Data36.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link36
