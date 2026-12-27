module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data33

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link33
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_1_-1, branch 5. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-2859271846222, 0, 0, 0, 0, 1138704886021, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1852643998374, 75050848949911, -70930202319, -6864444371550, 406246584738, -1203638371874, -40624658474, 0, -747863407495, 21820745275, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 17216425770224, -451377015067, -4221923122822, 484002711761, -488601211042, -34571622269, -34571622269, 3070434402842, 5964852304, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -15427007968916, -16666666666667, -3735758815522, 1092899975587, -402108859342, 20312329237, 20312329237, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨1309034379344, 6199925008026, 16666666666667, -50000000000000, -621220916544, -3333333333333, 40624658474, -895758946242, -336305411636, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-66578687168114, -4023545746362, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-66599619210709, -4020949524025, -2881779255321, -559030447682, -1764084247798, -257049245915, -1508416038, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-66906291721518, -4064178869265, -3357281805108, -608267988642, -1764084247798, -262253865301, -5964852304, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-69454546503074, -4221867952358, -5179486675166, -638296863027, 425118127929, -237866804259, -39098631031, 0, 0⟩ else
    ⟨-100000000000000, -8032392848187, -2514262552267, -939830395756, 1752913866159, 63529966999, -39098631031, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1563826715959, -69629580686, -913498403, -32680174883, -15336266760, -4669425029, -797931246, 809601077, 635100660⟩, -9895051256, -44682752458, 0, 0, 0, 0, 0, 0, 0, 386817042836, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨78723393130, 0, 38231018298⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 162263896⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 2539570181, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨19644408448, 12395137875, 0⟩ else
    ⟨16922816514, 250552943864, 0⟩

def rate : Rate := ⟨raw, Loss3Data33.form, 24701207280902, 4023545746362, prices, 31119932333, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -1328586080114
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -48058805885827 else -48058805885827) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -48058805885827) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 2982169428018 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1180783114482 else if t = 1 then -2386632363538 else if t = 2 then -6666666666667 else -50986770828326) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4346951040368 else if t = 2 then 9090909090909 else 7480352177559) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1506632845454 else 30344305621658) else 0)
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 335697746348 else if t = 1 then -232311866540 else if t = 2 then -786305332448 else 7166751591067) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -769230769231 else 490504590782) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -444444444444 else -6565698380479) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 4347826086957))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -3333333333333 else if i = 2 then 7142857142857 else 5873038744473)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1643622353737) else if i = 2 then (if t = 2 then 0 else -2134050798126) else (if t = 2 then 0 else 5894777502707))

def dual : Dual := ⟨rate, mass, red, seen, 1941194114173, pack, adj, cn, eq, mix, 162498633895, 18786301794, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -123912802606423 else if m = 1 then -193123273346999 else if m = 2 then -193123273346999 else if m = 3 then -136629591090417 else if m = 4 then -193123273346999 else if m = 5 then -136629591090417 else if m = 6 then -136629591090417 else -399893523121147)
def low (_j : Axis) : ℤ :=
  -79928382428976
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -8728141405048 else if t = 1 then 742644492978 else if t = 2 then 5667149777740 else -99999999999997) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12016769554054 else if t = 2 then 15791755909584 else 1805882793886) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 15464365244300 else 90519699746879) else 0)
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -7970934202147 else if e = 1 then -41304267535480 else if e = 2 then -38322098107462 else -41304267535480) else -41304267535480) else if i = 1 then (if a = 0 then (if e = 0 then 15092135269928 else if e = 1 then 15759196683856 else if e = 2 then 5274411645677 else 2292242217659) else (if e = 0 then 63120392057988 else if e = 1 then 62687349536172 else if e = 2 then 2292242217659 else 2292242217659)) else if i = 2 then (if a = 0 then (if e = 0 then 17078539079008 else if e = 1 then -1644031399833 else if e = 2 then -17685013279362 else 21123469636510) else (if e = 0 then 6493165983917 else if e = 1 then -12354516627298 else if e = 2 then -78876530363490 else 21123469636510)) else (if a = 0 then (if e = 0 then 33368825626278 else if e = 1 then 33368825626278 else if e = 2 then 36350995054296 else -66631174373722) else (if e = 0 then -33297841040389 else if e = 1 then -24283785926857 else if e = 2 then -66631174373722 else -66631174373722)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -160035808784958 else -160035808784958) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -160035808784958) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data33.points
  intervals := ⟨Loss3Data33.negative,Loss3Data33.positive,Loss3Data33.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link33
