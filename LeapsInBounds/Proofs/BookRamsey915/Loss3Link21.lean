module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data21

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link21
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 2. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -1561874594286, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1843289304242, 87508951327575, -5289952644701, -5385504398204, 54979238217, -1343708090009, -1975371035, 0, -3101851851852, 981874635, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -3091021533755, -10534638761907, -731254444643, 41482791743, -174514535524, -2963056553, -2963056553, -5326892808029, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 21221754515220, -15464119342392, -647406240371, 73205886259, -148618539591, -5228991876, -5228991876, -26118449946, 0, 0, 0, 0, 0, 0⟩ else
    ⟨1151570100254, -50000000000000, 16666666666667, -14665964605488, -5071655602313, -3333333333333, 1975371035, 1851851851852, -4566246764879, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98955539587762, -7262789668700, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98955539587762, -7262789668700, -2075038724247, -527795413644, 28684159282, -50038942054, -4069389993, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98967097096676, -7262354874577, -2078782946041, -527960989031, 33430366194, -49996901456, -4075200876, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99021950073170, -7265608970882, -2111030866449, -528399763908, 72020633459, -49528075334, -4650511811, 0, 0⟩ else
    ⟨-100000000000000, -7379651929931, -2077856613782, -571024923335, 376023456316, -27389386537, -10398496782, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2026834872535, -147310545895, -25191036109, -10988823348, 34468063684, -1459616392, -797931246, 108898349, -163792058⟩, -40948014, -44682752458, 0, 0, 0, 0, 0, 0, 0, 984808620788, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 2785807492⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨123876635, 0, 27174633⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨671997870, 176206386, 0⟩ else
    ⟨1573206632, 7303891327, 0⟩

def rate : Rate := ⟨raw, Loss3Data21.form, 17794194301606, 7262789668700, prices, 0, 181491564⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -6993427928004 else if j = 1 then -7001329412146 else -7001329412146)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then 7901484142 else 7901484142)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -28042288318700 else -28042288318700) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -44653644141516) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4612299843206 else if t = 1 then 1147393057745 else if t = 2 then 5979566290876 else 10678627189636) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4781543055794 else if t = 2 then 9090909090909 else 14671425888776) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -16834373535 else 3092105612621) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 52894751250 else if t = 1 then -218202014360 else if t = 2 then -436044342100 else -126356846423) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -832897201801) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1714034286190) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1741949253626))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7085457405186 else if i = 1 then -1217909993611 else if i = 2 then -5544146597085 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3477016327213) else (if t = 2 then 0 else -1847953980254))

def dual : Dual := ⟨rate, mass, red, seen, 5346355858484, pack, adj, cn, eq, mix, 0, 5335610389, 2037600438, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -208207593098225 else if m = 1 then -187287389592239 else if m = 2 then -186005299585850 else if m = 3 then -86415976826822 else if m = 4 then -186005299585850 else if m = 5 then -86415976826822 else if m = 6 then -85006090769481 else -82681208489970)
def low (j : Axis) : ℤ :=
  (if j = 0 then -125878195127403 else if j = 1 then -121766263783506 else -121766263783506)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -1375263532498 else if t = 1 then 5960375375252 else if t = 2 then 11916074824446 else 11013886569218) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11874832360258 else if t = 2 then 15723861431087 else 19213901691645) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 16780731670240 else 24031016889878) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 47754887873464))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 10933122160002 else if e = 1 then -22400211173331 else if e = 2 then -22400211173331 else -22400211173331) else -22400211173331) else if i = 1 then (if a = 0 then (if e = 0 then 16072623297310 else if e = 1 then 51177919162988 else if e = 2 then 4237536802826 else 4237536802826) else (if e = 0 then 74431187435922 else if e = 1 then 104237536802826 else if e = 2 then 4237536802826 else 4237536802826)) else if i = 2 then (if a = 0 then (if e = 0 then 14570738052594 else if e = 1 then 65119826109385 else if e = 2 then 115779535853878 else 37861341057910) else (if e = 0 then -12138658942090 else if e = 1 then 33166793459778 else if e = 2 then -62138658942090 else 37861341057910)) else (if a = 0 then 139106263836723 else (if e = 0 then 5772930503390 else if e = 1 then 40276796972524 else if e = 2 then 139106263836723 else 39106263836723)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -124411248185106 else -124411248185106) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -165584081963053) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data21.points
  intervals := ⟨Loss3Data21.negative,Loss3Data21.positive,Loss3Data21.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link21
