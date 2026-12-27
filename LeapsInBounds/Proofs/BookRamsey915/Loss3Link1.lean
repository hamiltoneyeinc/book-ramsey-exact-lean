module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data1

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link1
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_2_0_1_1_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨2, 2, 0, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨2959227252029, 0, 0, 0, 0, 323447128155, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨3143600585591, 81256759727626, -5690729217565, -7448993849513, 133788142746, -1862289035287, -4689334118, 0, -1395843057877, 3644858723, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 13860950475293, -11521432154691, 253294371683, 448677109007, 85794696081, -22552248977, -22552248977, -786456071562, 1062589775, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4024240425170, 33333333333333, -16666666666667, 1897285442164, 319551150245, 510239154821, -36039513005, -36039513005, -410779116691, 1007314032, 0, 0, 0, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-4545454545455, -50000000000000, 25000000000000, -50000000000000, 3895712753000, -174625717456, 694444444444, 1823301023105, -1707682987924, 0, 275252058, 0, 0, 0, 0⟩ else
    ⟨1473557534720, 50000000000000, -16666666666667, -13510457587436, -3283706957042, -2491103262216, 7469033820, 1284057116523, -3368890910787, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99868118531922, -10518511080662, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99868118531922, -10518511080662, -88154018422, -337791662928, 12013000174, -23446670589, -1300191664, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99871973870645, -10518810318475, -91118926016, -337099799388, -9091118442, -22552248977, -1062589775, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99879471142850, -10517894508230, -66258247435, -339973140148, -9606407310, -23025410881, -1007314032, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-99957821152155, -10526315789474, 12201358247, -327879947985, 37099423888, -27548055207, -2069415001, 0, 0⟩ else
    ⟨-99937720281012, -10510767897393, -36409081637, -343424028959, -8005369103, -23750259411, -954817208, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -214329667128, 4361948570, -7181139676, 15253017291, -462051659, -325481895, -1656037, -94164466⟩, -23541117, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 1022336962⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 24294355, 5591992⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 24734479, 63270256⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨0, 591581725, 103787424⟩ else
    ⟨0, 27799744, 511748698⟩

def rate : Rate := ⟨raw, Loss3Data1.form, 1367552313155, 10518511080662, prices, 193938481, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -33326038255739 else if j = 1 then -33333333333333 else -10415380462990)
def red (j : Axis) : ℤ :=
  (if j = 0 then -5375276608347 else if j = 1 then -6583436089425 else 7638537664)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -49431317124338 else -29293961358783) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -29293961358783) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then (if e = 1 then 4241480183440 else if e = 2 then 2267592849813 else 100000000000000) else 0)
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 211434407710 else if t = 1 then -6250000000000 else if t = 2 then -13388400590696 else -16666666666667) else if i = 1 then (if t = 0 then 0 else if t = 1 then 5555555555556 else if t = 2 then 10738426749193 else 18202846074708) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 521295659690 else 2714416467145) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -768300378121))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -634132331948 else if t = 1 then -229323270048 else if t = 2 then 698754045294 else 1160366690322) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -752985783936 else -1041666666667) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -1147179461422 else -3333333333333) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -2561300635791))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -10000000000000 else if i = 1 then 2777777777778 else if i = 2 then 4603437268177 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then -8333333333333 else -12500000000000) else if i = 1 then (if t = 2 then 262297145098 else 111785941354) else if i = 2 then (if t = 2 then -816778138486 else -490132011141) else (if t = 2 then -2048955327202 else -812487276474))

def dual : Dual := ⟨rate, mass, red, seen, 1176410154997, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -266990470734725 else if m = 1 then -272272358030494 else if m = 2 then -272272358030497 else if m = 3 then -63637201366014 else if m = 4 then -268234866233264 else if m = 5 then -68767343040292 else if m = 6 then -69982797598981 else -1601311925416)
def low (j : Axis) : ℤ :=
  (if j = 0 then -231520619926728 else if j = 1 then -229089710809382 else -200000000005115)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 16487440630648 else if t = 1 then 2334308254314 else if t = 2 then -10377591101442 else -17025449743114) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13949156141148 else if t = 2 then 17066381940154 else 23694922568751) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 29140308428326 else 40777608537562) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 60470946672714))
def lh (i : ℤ) (j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if j = 0 then (if a = 0 then (if e = 0 then -1617235640775 else if e = 1 then -47375755457335 else if e = 2 then -49349642790962 else 48382764359225) else -51617235640775) else if j = 1 then (if a = 0 then (if e = 0 then -1617235640775 else if e = 1 then -47375755457335 else if e = 2 then -49349642790962 else 48382764359225) else -51617235640775) else (if a = 0 then (if e = 0 then -2264129897085 else if e = 1 then -100000000000001 else if e = 2 then -100000000000001 else -100000000000001) else -100000000000001)) else if i = 1 then (if j = 0 then (if a = 0 then (if e = 0 then 9660696611347 else if e = 1 then 37727783982664 else if e = 2 then -17796430204367 else 79935976945820) else (if e = 0 then 72953229597726 else if e = 1 then -120064023054180 else if e = 2 then -20064023054180 else -20064023054180)) else if j = 1 then (if a = 0 then (if e = 0 then 9660696611347 else if e = 1 then 37727783982664 else if e = 2 then -17796430204367 else 79935976945820) else (if e = 0 then 72953229597726 else if e = 1 then -120064023054180 else if e = 2 then -20064023054180 else -20064023054180)) else (if a = 0 then (if e = 0 then 18018229771441 else if e = 1 then 12055893584561 else if e = 2 then -32144311923500 else -32144311923500) else (if e = 0 then 67855688076500 else if e = 1 then 57280666128114 else if e = 2 then -32144311923500 else -32144311923500))) else if i = 2 then (if j = 0 then (if a = 0 then (if e = 0 then 2204554587914 else if e = 1 then 37269575260678 else if e = 2 then 67741856048955 else 104154401115504) else (if e = 0 then 16908934338508 else if e = 1 then 54154401115504 else if e = 2 then -95845598884496 else 4154401115504)) else if j = 1 then (if a = 0 then (if e = 0 then 2204554587914 else if e = 1 then 37269575260678 else if e = 2 then 67741856048955 else 104154401115504) else (if e = 0 then 16908934338508 else if e = 1 then 54154401115504 else if e = 2 then -95845598884496 else 4154401115504)) else (if a = 0 then (if e = 0 then 9379127251627 else if e = 1 then 10382636050133 else if e = 2 then 10382636050133 else -89617363949867) else (if e = 0 then 10382636050133 else if e = 1 then 7789315185064 else if e = 2 then -189617363949867 else -89617363949867))) else (if j = 0 then (if a = 0 then (if e = 0 then 135465522231660 else if e = 1 then 139707002415100 else if e = 2 then 137733115081473 else 235465522231660) else (if e = 0 then 34315560682417 else if e = 1 then 69571942536647 else if e = 2 then -64534477768340 else 35465522231660)) else if j = 1 then (if a = 0 then (if e = 0 then 135465522231660 else if e = 1 then 139707002415100 else if e = 2 then 137733115081473 else 235465522231660) else (if e = 0 then 34315560682417 else if e = 1 then 69571942536647 else if e = 2 then -64534477768340 else 35465522231660)) else (if a = 0 then 27467643610170 else (if e = 0 then 27467643610170 else if e = 1 then 27463195619314 else if e = 2 then 27467643610170 else -72532356389830))))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then 4155349493976 else -48145296933041) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -48145296933041) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data1.points
  intervals := ⟨Loss3Data1.negative,Loss3Data1.positive,Loss3Data1.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link1
