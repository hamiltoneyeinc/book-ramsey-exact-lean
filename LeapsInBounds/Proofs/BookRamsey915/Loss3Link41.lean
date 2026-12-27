module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data41

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link41
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 4. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-3717632902555, 0, 0, 0, 0, 810146896729, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, -5277805062120, -6078707539970, -6248649138262, 434729803230, -1505672733709, -15611971540, 0, -3101851851852, 13751889720, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -16289232250882, -11000167380458, -2308530304856, 327851402336, -497174344558, -23417957310, -23417957310, -4472635399866, 5661932059, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 9801315758735, -16666666666667, -703016337886, 329603157241, -95620003975, -23543082660, -23543082660, -544985874858, 0, 0, 0, 0, 0, 0⟩ else
    ⟨417140662004, -50000000000000, 16666666666667, -13965668142369, 9603451240798, -3333333333333, 15611971540, 1851851851852, 2236754957116, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99871203486689, 3315388808202, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99871203486689, 3315388808202, 1808415861790, 242488515406, -459024441599, -97731168243, -5945903950, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99907660148969, 3311747934720, 1803942956006, 241285815464, -466356619420, -96799507680, -5661932059, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, 3304623024943, 1760689103761, 239784311259, -405139221882, -96276008451, -6530348549, 0, 0⟩ else
    ⟨-99889670949777, 3314349263865, 1821345100543, 239169495938, -366352317306, -96493086777, -7805985770, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040050423521, 67724018603, 37873907991, 4831196060, -10388630538, -1974542972, -107087826, 2070347, 18734520⟩, -1147129173, -44682752458, 0, 0, 0, 0, 0, 0, 0, -1044602606360, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨1021068197, 0, 193006458⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨109263382, 227554593, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨646113627, 672861454, 0⟩ else
    ⟨155171337, 64971521, 0⟩

def rate : Rate := ⟨raw, Loss3Data41.form, 30387665609147, -3315388808202, prices, 0, 375605869⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -13910755153465 else if j = 1 then -14190446518740 else -14416201828205)
def red (j : Axis) : ℤ :=
  (if j = 0 then -505446674740 else if j = 1 then -225755309465 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -24860154317362 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -24860154317362 else if k = 1 then -24860154317362 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 4266461891066 else if t = 1 then -3181782703553 else if t = 2 then -6548473400565 else -17452583096667) else if i = 1 then (if t = 0 then 0 else if t = 1 then 2924864847881 else if t = 2 then 9090909090909 else 12833449379313) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 2400804892688 else 9146123094684) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -109765797702 else if t = 1 then -137799613553 else if t = 2 then -112578991534 else 1420125430303) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -634544212691) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2297282284371) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3708669098921))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8010558067458 else if i = 1 then -1589657557873 else if i = 2 then -3924362397777 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 2636395519554) else (if t = 2 then 0 else -1332737120487))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 82986915167979 else if m = 1 then -251460039758563 else if m = 2 then -251460039758563 else if m = 3 then -134826114078187 else if m = 4 then -249639354874309 else if m = 5 then -132129256795528 else if m = 6 then -132129256795528 else -70223175450411)
def low (j : Axis) : ℤ :=
  (if j = 0 then -164251015131070 else if j = 1 then -165090089226898 else -171984951783412)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 2853910740254 else if t = 1 then 171101182731 else if t = 2 then -1777060696974 else -23322511974313) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12522690935000 else if t = 2 then 17017039623959 else 17500472569387) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 19362010142346 else 33334681358654) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000003978))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -5671028277103 else if e = 1 then -39004361610436 else if e = 2 then -39004361610436 else -39004361610436) else -39004361610436) else if i = 1 then (if a = 0 then (if e = 0 then 17206375803140 else if e = 1 then 37501723596644 else if e = 2 then -17153346585895 else -17153346585895) else (if e = 0 then -17719214115283 else if e = 1 then 11275068003657 else if e = 2 then -17153346585895 else -17153346585895)) else if i = 2 then (if a = 0 then (if e = 0 then 16938449519584 else if e = 1 then 34962503751607 else if e = 2 then 53266249348904 else 21724628641024) else (if e = 0 then -28275371358976 else if e = 1 then -1498446745708 else if e = 2 then -78275371358976 else 21724628641024)) else (if a = 0 then 76592274850572 else (if e = 0 then -5931021506802 else if e = 1 then 2301093138404 else if e = 2 then 76592274850572 else -23407725149428)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -78115975898700 else -112186812575042) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -112186812575042) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data41.points
  intervals := ⟨Loss3Data41.negative,Loss3Data41.positive,Loss3Data41.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link41
