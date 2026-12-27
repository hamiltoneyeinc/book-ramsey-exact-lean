module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data30

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link30
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 2. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 203799121218, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1675072496342, 100000000000000, -2161267709295, -5613489655113, 36965694948, -1290793309315, -3696569495, 0, -1810304895842, 5628344586, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 32449689374754, -4276243617417, -1425922187924, 39260429238, -238131154759, -2804316374, -2804316374, 2180052514996, 4019004276, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -6036317764853, -16666666666667, -532172506724, 64431235334, -16380364196, 1848284747, 1848284747, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -31335533919539, -411344736366, -1822480737459, 3696569495, 143638229176, -577502567892, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99314615697517, -7259856605411, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99314615697517, -7259856605411, -2068600057180, -527354908671, 10335702062, -50079468743, -3780059838, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99325140501807, -7259764432590, -2075328851435, -527737579707, 29074539945, -50034842594, -4019004276, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -7283503908640, -2626472042435, -517059977148, 498964906448, -36371560811, -12057139099, 0, 0⟩ else
    ⟨-99917111650641, -7295953827605, -1983139735407, -597142565231, 432028385840, -25683090246, -12634792227, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2032427329217, -147465959050, -26778187226, -10739364713, 34839689769, -1557839383, -797931246, 121060057, -169599008⟩, -2279402468, -44682752458, 0, 0, 0, 0, 0, 0, 0, 988171566436, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 2126538249⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨150487091, 0, 5760801⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨7611198772, 1477956452, 0⟩ else
    ⟨4791724603, 2256076387, 0⟩

def rate : Rate := ⟨raw, Loss3Data30.form, 17803547445857, 7259856605411, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -287524950117
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49272416199636 else -49272416199636) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49272416199636) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 621555933141 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4691438347752 else if t = 1 then -5145171592623 else if t = 2 then -6666666666667 else -49132474425722) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4873142292163 else if t = 2 then 9090909090909 else 6863414483026) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -242989157659 else 27567811556434) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 68722452159 else if t = 1 then -338584695110 else if t = 2 then -731875695399 else 7598246559438) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 535224248244) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6692621931257) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -1298964378969 else if i = 2 then 7142857142857 else 798500486389)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else -2319994174677) else (if t = 2 then 0 else 5284814058144))

def dual : Dual := ⟨rate, mass, red, seen, 727583800364, pack, adj, cn, eq, mix, 23253016454, 9728165170, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -209996685296739 else if m = 1 then -166420775481401 else if m = 2 then -166420775481401 else if m = 3 then -88306476503812 else if m = 4 then -166420775481401 else if m = 5 then -88306476503812 else if m = 6 then -88306476503812 else -267902792644327)
def low (_j : Axis) : ℤ :=
  -89813826797123
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -1786783756134 else if t = 1 then 3994002793994 else if t = 2 then 8699187555315 else -100000000000002) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12365389303734 else if t = 2 then 15639435546781 else 867833913504) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 13460604793616 else 88691307717263) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -1426593848526 else if e = 1 then -34759927181859 else if e = 2 then -34138371248718 else -34759927181859) else -34759927181859) else if i = 1 then (if a = 0 then (if e = 0 then 12684748009361 else if e = 1 then 30301338968158 else if e = 2 then 11814630772518 else 11193074839377) else (if e = 0 then 93544245770919 else if e = 1 then 110651018830109 else if e = 2 then 11193074839377 else 11193074839377)) else if i = 2 then (if a = 0 then (if e = 0 then 9003347066061 else if e = 1 then 15607601900680 else if e = 2 then 22677762025722 else 37231174498564) else (if e = 0 then 32439773031903 else if e = 1 then 38673728065635 else if e = 2 then -62768825501436 else 37231174498564)) else (if a = 0 then (if e = 0 then 77365735785056 else if e = 1 then 77365735785056 else if e = 2 then 77987291718197 else -22634264214944) else (if e = 0 then -8372149300433 else if e = 1 then 25316891687587 else if e = 2 then -22634264214944 else -22634264214944)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -155093086602716 else -155093086602716) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -155093086602716) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data30.points
  intervals := ⟨Loss3Data30.negative,Loss3Data30.positive,Loss3Data30.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link30
