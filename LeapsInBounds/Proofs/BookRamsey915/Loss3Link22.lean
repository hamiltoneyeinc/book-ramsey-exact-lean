module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data22

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link22
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 3. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 35953765875, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1219976223557, 86047113466307, -7935253979690, -5128156164874, 792687951824, -1206103904122, -28263465165, 0, -3101851851852, 14037534133, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -5405624206330, -13986579346772, -2361418128496, 593532768470, -333326778321, -42395197748, -42395197748, -5082979137110, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 13438087162428, -16666666666667, -2745413776661, 778685588298, -528452197436, -55620399164, -55620399164, -556683075560, 0, 0, 0, 0, 0, 0⟩ else
    ⟨339175136490, -50000000000000, 16666666666667, -14858405436271, 1542494530605, -3333333333333, 28263465165, 1851851851852, -2192707145006, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-84654570263733, -4255283758029, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-84654570263733, -4255283758029, 1586947174911, 830241310, -868709479191, -237017745581, -15588124867, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-84695779004867, -4252651359854, 1577687382760, 1485704909, -850477581782, -237271337009, -15682323317, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-86401428030053, -4333963293749, 182201121173, 22089153742, 380505852965, -199006305155, -36985304799, 0, 0⟩ else
    ⟨-100000000000000, -6116330540861, 1995284519042, -138247988032, 581348468962, -69751768685, -29814055899, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1779732362744, -80381989656, 55936319779, -5707671715, -867053921, -5872258138, -797931246, 537667561, 224292469⟩, -1224789778, -44682752458, 0, 0, 0, 0, 0, 0, 0, -1020456155766, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 19785391556⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨307462013, 0, 164524886⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨17115446301, 4917470982, 0⟩ else
    ⟨5242154611, 116315423927, 0⟩

def rate : Rate := ⟨raw, Loss3Data22.form, 24065608474712, 4255283758029, prices, 0, 504052046⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -19886946139339 else if j = 1 then -20000000000000 else -20000000000000)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then 113053860661 else 113053860661)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -33120411051287 else if k = 1 then 0 else -49853481463375) else (if k = 0 then -33120411051287 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -6188292420031 else if t = 1 then -5016573210321 else if t = 2 then -6018999829802 else -9929562395703) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4854439392931 else if t = 2 then 9090909090909 else 13658333284639) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 938206439286 else 8110421181012) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 368093266615 else if t = 1 then -139008832738 else if t = 2 then -592856494222 else 160493006258) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -572312310520) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1872531842176) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3426330689226))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8134212343583 else if i = 1 then -1947491163484 else if i = 2 then -5283297511110 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3259390750424) else (if t = 2 then 0 else -1448024239288))

def dual : Dual := ⟨rate, mass, red, seen, 146518536625, pack, adj, cn, eq, mix, 0, 0, 7841161658, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -69441963555629 else if m = 1 then -192873435334605 else if m = 2 then -192320926498089 else if m = 3 then -98816569711012 else if m = 4 then -192320926498089 else if m = 5 then -98816569711012 else if m = 6 then -97581085721273 else -70491199386144)
def low (j : Axis) : ℤ :=
  (if j = 0 then -97948740489166 else if j = 1 then -89110202974070 else -89110202974070)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -9570424931988 else if t = 1 then 1735207293847 else if t = 2 then 7563319361388 else -2302131676603) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11324415616492 else if t = 2 then 15491069173139 else 15912893722195) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 18051229611214 else 29173906871288) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000000128))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -251676361125 else if e = 1 then -33585009694458 else if e = 2 then -33585009694458 else -33585009694458) else -33585009694458) else if i = 1 then (if a = 0 then (if e = 0 then 15109393995525 else if e = 1 then 44888176298337 else if e = 2 then 2375521555036 else 2375521555036) else (if e = 0 then 72496870830838 else if e = 1 then 102375521555036 else if e = 2 then 2375521555036 else 2375521555036)) else if i = 2 then (if a = 0 then (if e = 0 then 15892728502927 else if e = 1 then 51633158350925 else if e = 2 then 88092469836265 else 33727810096222) else (if e = 0 then -16272189903778 else if e = 1 then 19927549184277 else if e = 2 then -66272189903778 else 33727810096222)) else (if a = 0 then 87638642837692 else (if e = 0 then -4866578607689 else if e = 1 then 19400130456843 else if e = 2 then 87638642837692 else -12361357162308)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -115833887692905 else -115833887692905) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -145504006440812) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data22.points
  intervals := ⟨Loss3Data22.negative,Loss3Data22.positive,Loss3Data22.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link22
