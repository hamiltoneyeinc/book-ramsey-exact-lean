module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data15

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link15
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 6. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨3544021412720, 0, 0, 0, 0, 575319352489, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1375239677898, 41818353843733, -4789093280019, -5012345848325, 66067892357, -1246004284343, -6606789236, 0, -762108370988, 3111513067, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -19581039638144, -25000000000000, -4444392520186, 16316402280427, -1063816897929, -33116876641, -33116876641, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨3661418229406, -33333333333333, -16666666666667, -12145313511590, 25259221364, -3030303030303, -8614396385, 15221185620, -4166666666667, 0, 0, 0, 0, 0, 0⟩ else
    ⟨588825563886, -50000000000000, 16666666666667, -50000000000000, 3514093058944, 410741845033, 6606789236, 1180514005925, -547468617924, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99112401363432, 10734990666184, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99114597524332, 10734718274135, -2216614296246, 9913311470, -190778558760, -33033946179, -1708818396, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99115960568581, 10735432117986, -2222508681924, 9547809915, -177102100818, -33116876641, -1900699947, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99696532118897, 10691320592716, -2728375006542, 8099111018, 322528589765, -14656027945, -10967441029, 0, 0⟩ else
    ⟨-100000000000000, 10728818553575, -1753890182990, -170609417461, 987522785686, 31531414705, -29674097985, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2023239190314, 219148061909, -31198932924, 1709246618, 31723087318, -2214215606, -797931246, 289068479, -103177177⟩, -25794294, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 204022961⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 17024503, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 0, 27590738⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 3628762492, 899382900⟩ else
    ⟨0, 3633183312, 3247426274⟩

def rate : Rate := ⟨raw, Loss3Data15.form, 17245376254015, -10734990666184, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -3716010107204
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -47952883731365 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -47952883731365 else if k = 1 then -47952883731365 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -10678605681786 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -20240338878093) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4993819010721 else if t = 2 then 12500000000000 else 27430541428279) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 7369996305569 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1426916853813 else if t = 1 then 222558966552 else if t = 2 then -832213797251 else 1226213401220) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1066610211955) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 2922499821763))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 2941176470588 else if i = 2 then -7902813892206 else 7979521904595)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -3889897887317) else if i = 1 then (if t = 2 then 0 else -418405634938) else if i = 2 then (if t = 2 then 0 else 5076092783310) else (if t = 2 then 0 else -3855448565164))

def dual : Dual := ⟨rate, mass, red, seen, -2047116268635, pack, adj, cn, eq, mix, 237392783877, 0, 950349973, 7738396259654, -16527917837482, -16396051767393, -16666666666667, 32240593456342⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -312081706402266 else if m = 1 then -317843883086705 else if m = 2 then -317843883086705 else if m = 3 then -128943263260602 else if m = 4 then -317843883086705 else if m = 5 then -128943263260602 else if m = 6 then -128943263260602 else -399833471933034)
def low (_j : Axis) : ℤ :=
  -128659627757603
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -37099838199138 else if t = 1 then -4043905270153 else if t = 2 then 8517501954308 else -19392690330793) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12186233203858 else if t = 2 then 17855452586134 else 27497906850222) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 26566090739176 else 83599455837340) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000001042))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -4027235467423 else if e = 1 then -37360568800756 else if e = 2 then -37360568800756 else -37360568800756) else -37360568800756) else if i = 1 then (if a = 0 then (if e = 0 then 8006029113810 else if e = 1 then 27686431128692 else if e = 2 then -39281294362255 else -39281294362255) else (if e = 0 then 35987355598656 else if e = 1 then 60718705637745 else if e = 2 then -39281294362255 else -39281294362255)) else if i = 2 then (if a = 0 then (if e = 0 then 6278536473468 else if e = 1 then 36325718455469 else if e = 2 then 66372900437470 else 23685578913027) else (if e = 0 then -20185434023819 else if e = 1 then 16337052685653 else if e = 2 then -76314421086973 else 23685578913027)) else (if a = 0 then (if e = 0 then 33388842688789 else if e = 1 then 33388842688789 else if e = 2 then 33388842688789 else -66611157311211) else (if e = 0 then -61321167419763 else if e = 1 then 33388842688789 else if e = 2 then -66611157311211 else -66611157311211)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -135670186118854 else -135670186118854) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -135670186118854) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data15.points
  intervals := ⟨Loss3Data15.negative,Loss3Data15.positive,Loss3Data15.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link15
