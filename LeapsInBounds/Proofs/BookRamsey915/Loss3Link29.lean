module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data29

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link29
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 1. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨3678115968013, 0, 0, 0, 0, -343415676602, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, -37299385468360, -2768424054440, -6054315268486, 136231403161, -1510276929749, -1302452245, 0, -1802899016387, 417655612, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -37919407930154, -5325029911652, -1932338883967, 83530657540, -470514470708, -5966475539, -5966475539, -3441254634702, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -3355663698261, -16666666666667, 535894382665, 126464519813, 143228031662, 651226123, 651226123, -1201563643862, 0, 0, 0, 0, 0, 0⟩ else
    ⟨3800864773356, -36587081742156, 16666666666667, -50000000000000, -546967779097, -1689715241103, 1302452245, 136232349720, -526713396986, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99355348714233, 10736535599513, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99355348714233, 10736535599513, 51260412174, 326905096570, -188084090551, -6512261225, 233570510, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99372048078213, 10738255033557, 31634650895, 328632900668, -176203398769, -5966475539, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99975789933837, 10717892381290, -449050612724, 340254477836, 214208446750, 6480303528, -6756392179, 0, 0⟩ else
    ⟨-100000000000000, 10699182393948, 184455410964, 244878075904, 294601018864, 24536147018, -10604403005, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2027943094923, 219148061909, 7433786617, 7355453260, 12478750441, -841274493, -344537344, 134770913, -47827703⟩, -11956926, -44682752458, 0, 0, 0, 0, 0, 0, 0, -800461214261, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 107464628⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨43637339, 0, 107464628⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨7232773426, 1165201139, 0⟩ else
    ⟨5284477937, 2334575348, 0⟩

def rate : Rate := ⟨raw, Loss3Data29.form, 3616705652962, -10736535599513, prices, 74005991, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -215089303906
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49237866842032 else -49237866842032) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49237866842032) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 467490794160 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -2495343934803 else if t = 1 then -5150593097568 else if t = 2 then -3528096908277 else -42366492397278) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3078323183285 else if t = 2 then 9090909090909 else 7160055111727) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1590780096620 else 27755572097923) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -236554406642 else if t = 1 then -300337250198 else if t = 2 then -350103946775 else 7692307692308) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 339461729838) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6452912048604) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -914339825973 else if i = 2 then -4175254850761 else 7692307692308)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1666666666667) else if i = 2 then (if t = 2 then 0 else 3306324737227) else (if t = 2 then 0 else 990019159044))

def dual : Dual := ⟨rate, mass, red, seen, 762133157968, pack, adj, cn, eq, mix, 18656093174, 8272391359, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -292788270790378 else if m = 1 then -273847707725645 else if m = 2 then -273847707725645 else if m = 3 then -169469537986827 else if m = 4 then -273847707725645 else if m = 5 then -169469537986827 else if m = 6 then -169469537986827 else -312864747673522)
def low (_j : Axis) : ℤ :=
  -89330135790668
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 6150414572692 else if t = 1 then 4591215605782 else if t = 2 then 5925014014485 else -97939505940384) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13243323785476 else if t = 2 then 16982136660417 else 4389228595997) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 15319671321218 else 86246133604316) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 2403909736214 else if e = 1 then -30929423597119 else if e = 2 then -30461932802959 else -30929423597119) else -30929423597119) else if i = 1 then (if a = 0 then (if e = 0 then 13958092132545 else if e = 1 then 34036490083068 else if e = 2 then -24148411781359 else -24615902575519) else (if e = 0 then -43095340456398 else if e = 1 then -23619954639459 else if e = 2 then -24615902575519 else -24615902575519)) else if i = 2 then (if a = 0 then (if e = 0 then 10089774445714 else if e = 1 then 37459953328038 else if e = 2 then 65165264742783 else 10176820670791) else (if e = 0 then -39823179329209 else if e = 1 then -12944076021424 else if e = 2 then -89823179329209 else 10176820670791)) else (if a = 0 then (if e = 0 then 62378417441974 else if e = 1 then 62378417441974 else if e = 2 then 62845908236134 else -37621582558026) else (if e = 0 then -4451728908846 else if e = 1 then 22236788940496 else if e = 2 then -37621582558026 else -37621582558026)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -155334932106870 else -155334932106870) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -155334932106870) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data29.points
  intervals := ⟨Loss3Data29.negative,Loss3Data29.positive,Loss3Data29.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link29
