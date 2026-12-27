module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data45

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link45
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 8. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -179423517965, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1928232779680, 87185554989753, -5189783965366, -5389635014609, 50377101805, -1343478020595, 0, 0, -3101851851852, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -3604530775086, -10349635360287, -821794726650, 30378102220, -195417351103, -2169864444, -2169864444, -5473077066938, 74412031, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 21440745397849, -15188225928426, -759535237454, 65932515982, -173382144763, -4709465427, -4709465427, 34655224163, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2249731109421, -50000000000000, 16666666666667, -14654158961113, 8810031604315, -3333333333333, 0, 1851851851852, 2211179734290, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99307852071579, -7653224361261, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99307852071579, -7653224361261, -2292364256092, -562163918588, -21375820469, -51391146085, -3425874176, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99311749090344, -7653707712425, -2291152970554, -563013741017, -14858082580, -51567167613, -3500286207, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99425383147755, -7661934738335, -2365882527607, -566307218536, 93896183787, -51006958412, -5082496481, 0, 0⟩ else
    ⟨-100000000000000, -7722945247485, -2401243242986, -638518882172, 626105816152, -19693103537, -16380259242, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2031627164492, -155575997277, -30935275082, -11128800235, 34067175188, -1848090650, -797931246, 160438084, -140689109⟩, -35172277, -44682752458, 0, 0, 0, 0, 0, 0, 0, 1073950735371, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 1875030919⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 30209448, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨727748631, 544398567, 0⟩ else
    ⟨2000358204, 4357555389, 0⟩

def rate : Rate := ⟨raw, Loss3Data45.form, 16322113378951, 7653224361261, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -9134160421606
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -25000000000000 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -24974842330024 else if k = 1 then -24974842330024 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4665514632255 else if t = 1 then -4510166584423 else if t = 2 then -5112451253538 else -5542981637418) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4695679302699 else if t = 2 then 9090909090909 else 14747393808921) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 156733687970 else 3286819298512) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 63537709060 else if t = 1 then -209639642071 else if t = 2 then -429562555332 else -199917664184) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -845405142216) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1661088148011) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1709666961046))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7143730098338 else if i = 1 then -1308416446159 else if i = 2 then -5953223999254 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3621225215086) else (if t = 2 then 0 else -1956087419699))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 0, 0, 1712937088, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -39484240568452 else if m = 1 then -185261536729532 else if m = 2 then -185261536729532 else if m = 3 then -84554951371504 else if m = 4 then -182878369621850 else if m = 5 then -81976498509671 else if m = 6 then -81976498509671 else -78815123784291)
def low (j : Axis) : ℤ :=
  (if j = 0 then -171503999054355 else if j = 1 then -171503999054355 else -185642955738737)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -1651980435556 else if t = 1 then 3084162382853 else if t = 2 then 6302007291176 else 3675470742182) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11873912082430 else if t = 2 then 15764746784589 else 19425080996180) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 16947954193870 else 23568905547600) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 47139940089152))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 1255964625755 else if e = 1 then -32077368707578 else if e = 2 then -32077368707578 else -32077368707578) else -32077368707578) else if i = 1 then (if a = 0 then (if e = 0 then 16122830351292 else if e = 1 then 37332836829673 else if e = 2 then 4912821090178 else 4912821090178) else (if e = 0 then 75344323608488 else if e = 1 then 104912821090178 else if e = 2 then 4912821090178 else 4912821090178)) else if i = 2 then (if a = 0 then (if e = 0 then 14908524952514 else if e = 1 then 38498982281198 else if e = 2 then 62089439609882 else 38481682876144) else (if e = 0 then -11518317123856 else if e = 1 then 20455788878113 else if e = 2 then -61518317123856 else 38481682876144)) else (if a = 0 then 140394958738457 else (if e = 0 then 7061625405124 else if e = 1 then 14096656184968 else if e = 2 then 140394958738457 else 40394958738457)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -79819694767630 else -108315695710349) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -108315695710349) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data45.points
  intervals := ⟨Loss3Data45.negative,Loss3Data45.positive,Loss3Data45.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link45
