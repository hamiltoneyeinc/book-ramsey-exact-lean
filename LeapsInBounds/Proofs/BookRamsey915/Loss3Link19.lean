module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data19

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link19
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -209338439408, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2322288696947, 89145700788384, -4521735001811, -5547204743639, 0, -1390487848968, 0, 0, -3101851851852, 889808951, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -223338551920, -9105926979081, -761509185627, 61693049, -197746215876, -4406646, -4406646, -5559989030296, 894124427, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 24480109984412, -9564527348735, -1215556923942, 14148297374, -313938627489, -1010592670, -1010592670, 1883900532617, 0, 0, 0, 0, 0, 0⟩ else
    ⟨1067448673474, -50000000000000, 16666666666667, -13979502128583, -3466663317904, -3175434126671, 0, 1851851851852, -3689203386614, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99505545904775, -10738111688530, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99505545904775, -10738111688530, -134060224649, -352878267992, 51153378334, -29266244796, -2421386155, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99512474448933, -10738255033557, -133366003228, -352931147748, 53587618590, -29251630612, -2425701631, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99526722332039, -10738111688530, -139982553621, -353254869077, 64049646008, -29337363077, -2564752059, 0, 0⟩ else
    ⟨-99510087643856, -10737830905301, -136204828248, -352661691000, 66524564223, -29491586707, -2657412395, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -217893552017, 12430360696, -8365431231, 23857490540, -327938693, -533302373, -14900480, -137748970⟩, 33350539, -44682752458, 0, 0, 0, 0, 0, 0, 0, 705756535983, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 3832977482⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨88812690, 8959064, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨325791189, 0, 0⟩ else
    ⟨35044989, 0, 17548952⟩

def rate : Rate := ⟨raw, Loss3Data19.form, 2135529352744, 10738111688530, prices, 0, 102998303⟩

def mass (_j : Axis) : ℤ :=
  -17891055346866
def red (_j : Axis) : ℤ :=
  9006681532
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -29744633481819 else -29744633481819) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -46411300148485) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4233644065382 else if t = 1 then -4738069532678 else if t = 2 then -5212015882384 else 14558726496633) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4489662698923 else if t = 2 then 9090909090909 else 20170091047244) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 192688268537 else -6629630592355) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -22836404315 else if t = 1 then -218938298719 else if t = 2 then -361785755254 else -4148463479531) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -1780527900852) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else 562064406868) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7577995797301 else if i = 1 then -1690764358372 else if i = 2 then -6534553508160 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3708137178444) else (if t = 2 then 0 else -3751556702540))

def dual : Dual := ⟨rate, mass, red, seen, 3588699851515, pack, adj, cn, eq, mix, 0, 0, 765788602, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -26538407530219 else if m = 1 then -183212234736090 else if m = 2 then -182402999094462 else if m = 3 then -76628137097928 else if m = 4 then -182402999094462 else if m = 5 then -76628137097928 else if m = 6 then -75746416249200 else -199117253831744)
def low (j : Axis) : ℤ :=
  (if j = 0 then -49758202081266 else if j = 1 then -29693957721049 else -29693957721049)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 593746512190 else if t = 1 then 3264874762163 else if t = 2 then 5540568575934 else 55186055870351) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12061951395872 else if t = 2 then 15957443827627 else 32130989222506) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 16966585111614 else -4811316833493) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -95992937542544))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 1465369075856 else if e = 1 then -31867964257477 else if e = 2 then -31867964257477 else -31867964257477) else -31867964257477) else if i = 1 then (if a = 0 then (if e = 0 then 16088786536882 else if e = 1 then 48826756520833 else if e = 2 then 5595921754361 else 5595921754361) else (if e = 0 then 76455658303458 else if e = 1 then 105595921754361 else if e = 2 then 5595921754361 else 5595921754361)) else if i = 2 then (if a = 0 then (if e = 0 then 14103973380875 else if e = 1 then 62108519245327 else if e = 2 then 110113065109779 else 41123954300583) else (if e = 0 then -8876045699417 else if e = 1 then 35530793631989 else if e = 2 then -58876045699417 else 41123954300583)) else (if a = 0 then 100294248722906 else (if e = 0 then 8698686102624 else if e = 1 then 31668553317789 else if e = 2 then 100294248722906 else 294248722906)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -117261066269505 else -117261066269505) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -156494966714960) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data19.points
  intervals := ⟨Loss3Data19.negative,Loss3Data19.positive,Loss3Data19.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link19
