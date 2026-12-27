module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data13

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link13
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 4. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨3582217826661, 0, 0, 0, 0, 529742870093, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1659464475115, 27744334072160, -5705768567623, -5251235314125, 176269378583, -1300817743154, -17626937858, 0, -2553859593276, 8646528879, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -18129009467309, -25000000000000, -4470255075712, 15264622830518, -1037617059779, -45487756808, -45487756808, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨1183235450781, -33333333333333, -4661343273832, -12000849814926, 94392238604, -3030303030303, -27483331673, 45110269531, -4166666666667, 0, 24884974272, 0, 0, 0, 0⟩ else
    ⟨3153532094123, -50000000000000, 16666666666667, -50000000000000, 16666666666667, -2230552249697, 17626937858, 1083271357982, -717202237648, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98998945922176, 10723568602954, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99068593556893, 10714930136632, 1847764279296, 474661250984, -542768292725, -88134689292, -4782946569, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99099277754433, 10712133383135, 1836095651151, 473583134035, -523649188105, -87511726994, -4949886619, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99385391141258, 10687804927581, 1620852455719, 471701005438, -296817958494, -79774312141, -8936883021, 0, 0⟩ else
    ⟨-99117355268916, 10738255033557, 2102663671896, 439081116212, -185757748065, -75284251492, -13930409475, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, 219148061909, 55127221782, 9775016755, -16237620333, -2075488767, -84332247, 61808318, 77087079⟩, -194540099, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 3421103609, 4339005522⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 539904145, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 746233690, 31532451⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 2615464542, 380234831⟩ else
    ⟨0, 0, 917901913⟩

def rate : Rate := ⟨raw, Loss3Data13.form, 30428887414795, -10723568602954, prices, 0, 172632332⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -15869253787982
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -48691987915337 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -48691987915337 else if k = 1 then -48691987915337 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -10110156087350 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -21022327633683) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4928848048746 else if t = 2 then 12500000000000 else 28913843882562) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 7061430559033 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1305587652138 else if t = 1 then 194535910237 else if t = 2 then -766930708205 else 1979991983025) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -769015538255) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 1708907168233))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -750793513403 else if i = 2 then -7991414602521 else 1869742222462)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 5184355579877) else (if t = 2 then 0 else -4462202989268))

def dual : Dual := ⟨rate, mass, red, seen, -1308012084663, pack, adj, cn, eq, mix, 111443275798, 0, 2474943309, 13459151636699, -15400059283248, -14918477493230, -6055991996586, 31107540414544⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -311124600272398 else if m = 1 then -309238110608541 else if m = 2 then -309238110608541 else if m = 3 then -130439539109001 else if m = 4 then -309238110608541 else if m = 5 then -130439539109001 else if m = 6 then -130439539109001 else -347728944250617)
def low (_j : Axis) : ℤ :=
  -100299200802044
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -33945278955586 else if t = 1 then -3588452573267 else if t = 2 then 7851127726297 else -28918352999883) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12405487039146 else if t = 2 then 18022306745078 else 24153088921979) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 26356492034500 else 83637288885992) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000002134))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -3708200090651 else if e = 1 then -37041533423984 else if e = 2 then -37041533423984 else -37041533423984) else -37041533423984) else if i = 1 then (if a = 0 then (if e = 0 then 13587296463987 else if e = 1 then 38801927671747 else if e = 2 then -36412703536013 else -36412703536013) else (if e = 0 then 19010969702445 else if e = 1 then 61068536955455 else if e = 2 then -36412703536013 else -36412703536013)) else if i = 2 then (if a = 0 then (if e = 0 then 16408414969571 else if e = 1 then 49870621661790 else if e = 2 then 83332828354009 else 23186820297265) else (if e = 0 then -26813179702735 else if e = 1 then 24160622689523 else if e = 2 then -76813179702735 else 23186820297265)) else (if a = 0 then (if e = 0 then 50757018583747 else if e = 1 then 50757018583747 else if e = 2 then 50757018583747 else -49242981416253) else (if e = 0 then -78411780500587 else if e = 1 then 50757018583747 else if e = 2 then -49242981416253 else -49242981416253)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -140843915406022 else -140843915406022) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -140843915406022) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data13.points
  intervals := ⟨Loss3Data13.negative,Loss3Data13.positive,Loss3Data13.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link13
