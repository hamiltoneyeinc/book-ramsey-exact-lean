module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data43

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link43
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 6. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-3479285177875, 0, 0, 0, 0, -717106510100, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 5045015874407, -5745791998217, -5716847075098, 101158896696, -1546073584331, -3618220446, 0, -1234693658948, 2692971142, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -15598806858735, -11293219363263, -680342864916, 75982629357, -398382016674, -5427330668, -5427330668, -4447204883894, 884900781, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 16055875522332, -16666666666667, 1399238804599, 76613333308, 4696635431, -5472380951, -5472380951, 535160649927, 0, 0, 0, 0, 0, 0⟩ else
    ⟨1521386809386, -50000000000000, 16666666666667, -15754693485954, -2176398588314, -3333333333333, 3618220446, 1851851851852, -3147777163975, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99946527279794, 528776645507, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99950443211575, 528290948542, -1248383866854, -199499301960, -71816628319, -36489928527, -2511082626, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99952025295366, 528430943084, -1248097831791, -199574939850, -71164032732, -36561807412, -2512122488, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, 525714911266, -1274241860040, -200115543237, -37817315144, -36274853693, -2995523461, 0, 0⟩ else
    ⟨-99946527279794, 528776645507, -1252461575810, -200792672098, -25178546688, -36272111229, -3436331930, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2039978553371, 10822802822, -25182386511, -4085823330, -1467109731, -756582099, -53894387, 2076945, 6283964⟩, 2387544475, -44682752458, 0, 0, 0, 0, 0, 0, 0, 268893943659, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 96293298⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 30356060, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨41704458, 21606401, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨442884429, 191358390, 0⟩ else
    ⟨0, 0, 0⟩

def rate : Rate := ⟨raw, Loss3Data43.form, 22670196766341, -528776645507, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -15167490240683 else if j = 1 then -15167490240684 else -15167490240683)
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -30821678159106 else -30821678159105) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -30821678159105) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 4598479116339 else if t = 1 then 2894848319897 else if t = 2 then 5272771421063 else 6278963365345) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3086468250367 else if t = 2 then 9090909090909 else 14576425131786) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1754391282741 else 4455183421020) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -223838787693 else if t = 1 then -178992637716 else if t = 2 then -80892049870 else 291554769353) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -951974071851) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1699004434250) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1673892078776))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -6938858311843 else if i = 1 then 2500000000000 else if i = 2 then -4283411240957 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -617158192904) else if i = 2 then (if t = 2 then 0 else 2598971252487) else (if t = 2 then 0 else -2402158938473))

def dual : Dual := ⟨rate, mass, red, seen, 2555668419791, pack, adj, cn, eq, mix, 0, 0, 813610854, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -84940763288161 else if m = 1 then -252835781745804 else if m = 2 then -252835781745804 else if m = 3 then -127511385588528 else if m = 4 then -250304414517420 else if m = 5 then -125682323060493 else if m = 6 then -125682323060494 else -93923848589858)
def low (j : Axis) : ℤ :=
  (if j = 0 then -106258717098193 else if j = 1 then -106522796571573 else -86542428830390)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 5819808480018 else if t = 1 then 3761117310508 else if t = 2 then 3920022688710 else 512427059011) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12684294337454 else if t = 2 then 16981058370675 else 21657947706444) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 18571671518920 else 24519509353604) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 43739092095442))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 5019745570700 else if e = 1 then -28313587762633 else if e = 2 then -28313587762633 else -28313587762633) else -28313587762633) else if i = 1 then (if a = 0 then (if e = 0 then 17489181757300 else if e = 1 then 46954713398568 else if e = 2 then -17611927248487 else -17611927248487) else (if e = 0 then -6574952985918 else if e = 1 then 20378923481122 else if e = 2 then -17611927248487 else -17611927248487)) else if i = 2 then (if a = 0 then (if e = 0 then 16150953214893 else if e = 1 then 63219616359115 else if e = 2 then 111015495001864 else 24162871470621) else (if e = 0 then -25837128529379 else if e = 1 then 19127500435442 else if e = 2 then -75837128529379 else 24162871470621)) else (if a = 0 then 135358717136830 else (if e = 0 then 2025383803497 else if e = 1 then 38041186846751 else if e = 2 then 135358717136830 else 35358717136830)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -60561078362800 else -153774202316405) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -153774202316405) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data43.points
  intervals := ⟨Loss3Data43.negative,Loss3Data43.positive,Loss3Data43.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link43
