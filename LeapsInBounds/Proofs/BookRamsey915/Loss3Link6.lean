module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data6

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link6
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_1, branch 1. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-1014328487938, 0, 0, 0, 0, 825725451497, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 93612351033092, -21131781923480, -3619659603675, 17319071496122, -737691723361, -4969606572, 0, -2447250009561, 2740744037, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 24627673898143, -25000000000000, -6371013188441, 17358422855194, -1425891421587, 0, 0, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, 7292407727780, -10315717160582, -50000000000000, -2079744560756, 2484803286, 2484803286, -729996037035, 0, 578748747, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -38942757550971, 16666666666667, -50000000000000, 16666666666667, -3333333333333, 5268724076, 976661774266, -1107953853070, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99927333457109, -10730214771245, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99927425170644, -10730203395922, -98488016362, -346080841014, 24426597438, -24848032858, -1586069108, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99931760618107, -10730763876485, -97485562800, -345878094264, 5109843219, -24172783237, -1330128357, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99976173667633, -10725428248230, -63214364903, -349811788109, 5603905689, -25086419591, -1240990360, 0, 0⟩ else
    ⟨-100000000000000, -10738255033557, -12335746323, -336309458011, 49392100065, -28517800748, -2335244533, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040393333006, -218858871934, -679698665, -7224073878, 2215048593, -447413650, -66941157, -14747022, -6647697⟩, -3421753344, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 9753335, 392881240⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 710958⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 34319077, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 39724297, 338881986⟩ else
    ⟨0, 532911464, 30395070⟩

def rate : Rate := ⟨raw, Loss3Data6.form, 1500905512295, 10730214771245, prices, 122479099, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49870375738979 else -49870375738979) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -49870375738979) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5492567212664 else if t = 1 then -8333333333333 else if t = 2 then -7595254092577 else -7710709769036) else if i = 1 then (if t = 0 then 0 else if t = 1 then -12017642268 else if t = 2 then 7041678704276 else 13823900930731) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 10531527507958 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1286640564353 else if t = 1 then 339386785666 else if t = 2 then -468809423683 else -1106298649588) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1067666993630) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -2038565476279) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1618097987004))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -392181273548 else if i = 2 then -7192874310506 else 4168437358652)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 5278606949810) else (if t = 2 then 0 else -295464450433))

def dual : Dual := ⟨rate, mass, red, seen, 129624261021, pack, adj, cn, eq, mix, 18681956268, 0, 665064178, 762728667227, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -117340234482510 else if m = 1 then -107738397634592 else if m = 2 then -107738397634592 else if m = 3 then -62420444743852 else if m = 4 then -107738397634592 else if m = 5 then -62420444743852 else if m = 6 then -62420444743852 else -261927405305441)
def low (_j : Axis) : ℤ :=
  -98185260340817
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -33452654673178 else if t = 1 then -6063479116648 else if t = 2 then 2791620701894 else 9427529735669) else if i = 1 then (if t = 0 then 0 else if t = 1 then 10152982960044 else if t = 2 then 16546351389522 else 22475249592012) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 29462686929454 else 43415434818919) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000001720))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -5780078160479 else if e = 1 then -39113411493812 else if e = 2 then -39113411493812 else -39113411493812) else -39113411493812) else if i = 1 then (if a = 0 then (if e = 0 then 11830508730811 else if e = 1 then 52094923380159 else if e = 2 then 30753867455456 else 30753867455456) else (if e = 0 then 90675122935933 else if e = 1 then 130753867455456 else if e = 2 then 30753867455456 else 30753867455456)) else if i = 2 then (if a = 0 then (if e = 0 then 23351937198229 else if e = 1 then 67485111529389 else if e = 2 then 110277610023807 else 45859851752259) else (if e = 0 then 10285894952513 else if e = 1 then 54345490891456 else if e = 2 then -54140148247741 else 45859851752259)) else (if a = 0 then (if e = 0 then 74277228137186 else if e = 1 then 74277228137186 else if e = 2 then 74277228137186 else -25722771862814) else (if e = 0 then -59056105196147 else if e = 1 then 74277228137186 else if e = 2 then -25722771862814 else -25722771862814)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -150907369824898 else -150907369824898) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -150907369824898) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data6.points
  intervals := ⟨Loss3Data6.negative,Loss3Data6.positive,Loss3Data6.intervals⟩

theorem normalOK : caps.normalsOK shape (1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link6
