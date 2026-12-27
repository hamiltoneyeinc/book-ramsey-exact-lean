module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data20

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link20
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 1. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-4347826086957, 0, 0, 0, 0, 1376410113766, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨180509090239, 82986962145403, -4610113965732, -4823038012839, 12834661246, -1203215507854, -1283466125, 0, -1091402702489, 634146476, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -20621780275931, -9187520904102, -87786235749, 89564417751, -10461109815, -6397458411, -6397458411, -3569712279861, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 2066682252672, -15793283984464, -566637946491, 96885901875, -127107078993, -6920421562, -6920421562, -487587279619, 0, 0, 0, 0, 0, 0⟩ else
    ⟨348465229556, -50000000000000, 16666666666667, -15220891899167, 3950243224725, -3333333333333, 3123871323, 1851851851852, 7942114964, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98674585364405, 6768564361965, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98674585364405, 6768564361965, 28434276585, 204783161546, -128825960036, -6417330623, 7586586, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98675594346782, 6768674038257, 27345538046, 204904142234, -128472944049, -6397458411, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-98866886780865, 6760639311338, -130141640630, 207928886899, 4337697815, -2016383376, -2325075621, 0, 0⟩ else
    ⟨-100000000000000, 6612128667095, 62772671046, 179140914439, 82982994519, 13094348351, -3273587088, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2021349374580, 139074410146, 18826657599, 3894229285, 35699096084, -536090869, -797931246, 103836545, -205810661⟩, -51452665, -44682752458, 0, 0, 0, 0, 0, 0, 0, -563347286328, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 2880108450⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨1918727, 0, 6854768⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨1975472243, 495315664, 0⟩ else
    ⟨986951472, 9777230929, 0⟩

def rate : Rate := ⟨raw, Loss3Data20.form, 2677688762562, -6768564361965, prices, 5252374, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -12930747544931 else if j = 1 then -12764395720994 else -12764395720994)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then -166351823937 else -166351823937)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -29532926460902 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -29532926460902 else if k = 1 then -46221786930317 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 3309407332349 else if t = 1 then -64910132066 else if t = 2 then -7692307692308 else -22416308320453) else if i = 1 then (if t = 0 then 0 else if t = 1 then 5882352941176 else if t = 2 then 8959797337406 else 12477037782720) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -1356736994067 else 5379745568394) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 207683750921 else if t = 1 then -254682665256 else if t = 2 then -663794643565 else 1179877391051) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -417208047189) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2607910166475) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3778722114124))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7160378208233 else if i = 1 then 2500000000000 else if i = 2 then -2364507077144 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -758608744165) else if i = 2 then (if t = 2 then 0 else 1720984299332) else (if t = 2 then 0 else -1375942251268))

def dual : Dual := ⟨rate, mass, red, seen, -3778213069683, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 50441889809816 else if m = 1 then -223164430985913 else if m = 2 then -222181648474243 else if m = 3 then -137917584091854 else if m = 4 then -222181648474243 else if m = 5 then -137917584091854 else if m = 6 then -136840122570335 else -97318244906514)
def low (j : Axis) : ℤ :=
  (if j = 0 then -152894982972938 else if j = 1 then -155023019018103 else -155023019018103)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5399777523946 else if t = 1 then 558054420796 else if t = 2 then 3123689911281 else -23596866766259) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11312862031552 else if t = 2 then 14833784251051 else 12906512121053) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 15468304264258 else 34511228350648) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000003700))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -9634870796362 else if e = 1 then -42968204129695 else if e = 2 then -42968204129695 else -42968204129695) else -42968204129695) else if i = 1 then (if a = 0 then (if e = 0 then 15099702638258 else if e = 1 then 34966816665882 else if e = 2 then -7721476995046 else -7721476995046) else (if e = 0 then 68444650280962 else if e = 1 then 92278523004954 else if e = 2 then -7721476995046 else -7721476995046)) else if i = 2 then (if a = 0 then (if e = 0 then 13458938496435 else if e = 1 then 41008996658837 else if e = 2 then 68603442426736 else 20694138636240) else (if e = 0 then -29305861363760 else if e = 1 then 2233149297758 else if e = 2 then -79305861363760 else 20694138636240)) else (if a = 0 then 67560585031261 else (if e = 0 then -14059592029771 else if e = 1 then 4429407356843 else if e = 2 then 67560585031261 else -32439414968739)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -109301467976480 else -109301467976480) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -130725940443527) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data20.points
  intervals := ⟨Loss3Data20.negative,Loss3Data20.positive,Loss3Data20.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link20
