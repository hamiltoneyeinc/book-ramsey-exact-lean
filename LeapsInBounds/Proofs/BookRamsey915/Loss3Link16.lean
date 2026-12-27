module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data16

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link16
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_2_0_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-1517127715863, 0, 0, 0, 0, 1068014097945, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨3084315426593, 74682870935506, -5105740661934, -4883617507794, 53608368261, -1220393840720, -5360836826, 0, -3101851851852, 4648282215, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -5753313166129, -10433392828804, -3208789363332, 686877832361, -801176268376, 0, 0, -6250000000000, 1950255994, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 17619341371472, -16382824564169, -4907739381535, 707448372395, -1227345072094, 1941835395, 1941835395, -431527311146, 0, 0, 0, 0, 0, 0⟩ else
    ⟨109772462307, -38591532510920, 16666666666667, -14609179925259, -3019126700263, -3333333333333, 6848555592, 1851851851852, -3827621086015, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99929923061434, -10526185718249, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99930063805710, -10526168261595, -117711492698, -343261760093, 34883620302, -26804184130, -1967863802, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99930971760682, -10526315789474, -116115833622, -343438916181, 34092944374, -26807958025, -1950255994, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99934755210117, -10525789852790, -111313056419, -344015009220, 34327818613, -26927050417, -1941835395, 0, 0⟩ else
    ⟨-99941104687272, -10525160682190, -107643910433, -344364396628, 34471594968, -27010849933, -1936559030, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -214642734795, 2477222814, -7049339601, 16150525108, -647094530, -342415331, 20838213, -102622279⟩, -25655570, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 543232082⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 1091041⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 8129452, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 6358463, 31100054⟩ else
    ⟨0, 11307258, 75372012⟩

def rate : Rate := ⟨raw, Loss3Data16.form, 1851243891369, 10526185718249, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -13501308088434 else if j = 1 then -13501308088434 else -16666666666667)
def red (j : Axis) : ℤ :=
  (if j = 0 then -117948617682 else if j = 1 then -117948617682 else -1518588530864)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -29426476920672 else -31709476166380) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -31709476166379) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 235897235363 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5827475142094 else if t = 1 then -7692307692308 else if t = 2 then -9536232768937 else -11164178997735) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3047259936287 else if t = 2 then 10000000000000 else 18061816240722) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 7061584060051 else 17582279068722) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1323226827348 else if t = 1 then 370612717960 else if t = 2 then -367715677143 else -896537709739) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -892857142857 else -1186416807135) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -1000000000000 else -2181597658778) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3274309499477))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -6313279794906 else if i = 1 then -1182560570961 else if i = 2 then -7343399003794 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 4404996703740) else (if t = 2 then 0 else -1446570344791))

def dual : Dual := ⟨rate, mass, red, seen, 3906856412661, pack, adj, cn, eq, mix, 23238708360, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 77571703944258 else if m = 1 then -218931865608093 else if m = 2 then -218931865608093 else if m = 3 then -106169921295110 else if m = 4 then -216296986750024 else if m = 5 then -107802730979153 else if m = 6 then -107802730979153 else -59122135774662)
def low (j : Axis) : ℤ :=
  (if j = 0 then -160680417698923 else if j = 1 then -160680417698924 else -143541423199832)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -34403897511048 else if t = 1 then -6953993529368 else if t = 2 then 508247411081 else 5246905638941) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11381575362880 else if t = 2 then 18091070756774 else 25208239022844) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 32409410147008 else 38108276829066) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999999970))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -7476098685615 else if e = 1 then -40809432018948 else if e = 2 then -40573534783585 else -40809432018948) else -40809432018948) else if i = 1 then (if a = 0 then (if e = 0 then 15209423551708 else if e = 1 then 49515312219472 else if e = 2 then -6074724634324 else -6310621869687) else (if e = 0 then 62667535272700 else if e = 1 then 93689378130313 else if e = 2 then -6310621869687 else -6310621869687)) else if i = 2 then (if a = 0 then (if e = 0 then 18972552156446 else if e = 1 then 66649040405904 else if e = 2 then 114561425890725 else 29848491560387) else (if e = 0 then -20151508439613 else if e = 1 then 25206428053128 else if e = 2 then -70151508439613 else 29848491560387)) else (if a = 0 then (if e = 0 then 126865398482519 else if e = 1 then 126865398482519 else if e = 2 then 127101295717882 else 126865398482519) else (if e = 0 then -6467934850814 else if e = 1 then 126865398482519 else if e = 2 then 126865398482519 else 26865398482519)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -58238982342903 else -139319582303490) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -139319582303490) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data16.points
  intervals := ⟨Loss3Data16.negative,Loss3Data16.positive,Loss3Data16.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link16
