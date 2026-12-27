module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data23

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link23
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 4. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -102319131896, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1850131783054, 95051128309290, -6306880617491, -5639500750780, 655082275779, -1287154303413, -16999322553, 0, -1130922643988, 8559082755, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -4890285692979, -10797137115568, -2883214503783, 463096118582, -319447966050, -33078294184, -33078294184, -5223066668467, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 14718909889736, -15900580785516, -1953170687697, 463661214844, -332682555171, -33118658203, -33118658203, -823110317779, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-633720499145, -50000000000000, 16666666666667, -14137381588778, -3233518389605, -3333333333333, 32157943263, 1851851851852, -4277379015530, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99897601138360, -3247839847528, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99897601138360, -3247839847528, 1720808757244, 27819388171, -411366287407, -112236113782, -7269128158, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99933884745022, -3250601972134, 1709945999543, 26418286060, -402549056715, -111435754591, -7209706680, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -3254492107890, 1694783702676, 25933917835, -378827313522, -111288095958, -7501196418, 0, 0⟩ else
    ⟨-99926535717884, -3251253003401, 1712718425215, 27259739029, -357081065683, -111823030735, -8130057601, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040464716295, -66365802636, 36022268641, 535988374, -8995112821, -2257565936, -140008582, -4682158, 14747245⟩, -2503162110, -44682752458, 0, 0, 0, 0, 0, 0, 0, -846715632545, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨803674259, 255280103, 0⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨215599647, 172632788, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨750230961, 415766273, 0⟩ else
    ⟨21784774, 213322242, 0⟩

def rate : Rate := ⟨raw, Loss3Data23.form, 31086142922220, 3247839847528, prices, 0, 486635777⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -7154827585179 else if j = 1 then -7391354602959 else -7391354602959)
def red (j : Axis) : ℤ :=
  (if j = 0 then -229164210407 else if j = 1 then 7362807373 else 7362807373)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -28910592884981 else -28910592884981) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -45458996042757) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5414731229743 else if t = 1 then -4989338848769 else if t = 2 then -5477781177993 else -11169860397411) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4548485430599 else if t = 2 then 9090909090909 else 13175607031146) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 901711169621 else 8033405075557) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 213381028557 else if t = 1 then -159868498732 else if t = 2 then -479863588151 else 740407561249) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -545891534465) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2152759366922) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3652123475649))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7761548119254 else if i = 1 then 2500000000000 else if i = 2 then -5066512830901 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -720929207864) else if i = 2 then (if t = 2 then 0 else 3403372759878) else (if t = 2 then 0 else -1042767763648))

def dual : Dual := ⟨rate, mass, red, seen, 4541003957243, pack, adj, cn, eq, mix, 0, 0, 3604853340, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -50691894991115 else if m = 1 then -189886662634194 else if m = 2 then -188828521049922 else if m = 3 then -100214859177071 else if m = 4 then -188828521049922 else if m = 5 then -100214859177071 else if m = 6 then -98474626488222 else -64817774613232)
def low (j : Axis) : ℤ :=
  (if j = 0 then -136205721438087 else if j = 1 then -134400708279266 else -134400708279266)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5547906742482 else if t = 1 then 2282928747308 else if t = 2 then 6647503173547 else -9011383504861) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11648617213780 else if t = 2 then 15787513145755 else 15529305077899) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 17940199113800 else 31410986584113) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000002048))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 716233923272 else if e = 1 then -32617099410061 else if e = 2 then -32617099410061 else -32617099410061) else -32617099410061) else if i = 1 then (if a = 0 then (if e = 0 then 15676746790886 else if e = 1 then 42887169699045 else if e = 2 then 3371112455401 else 3371112455401) else (if e = 0 then 80590792802967 else if e = 1 then 103371112455401 else if e = 2 then 3371112455401 else 3371112455401)) else if i = 2 then (if a = 0 then (if e = 0 then 15584194711657 else if e = 1 then 59337605013645 else if e = 2 then 103327542333412 else 33261713607756) else (if e = 0 then -16738286392244 else if e = 1 then 22703284162908 else if e = 2 then -66738286392244 else 33261713607756)) else (if a = 0 then 129581887735425 else (if e = 0 then -3751445597908 else if e = 1 then 27032376363173 else if e = 2 then 129581887735425 else 29581887735425)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -131897139279250 else -131897139279250) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -165599291718350) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data23.points
  intervals := ⟨Loss3Data23.negative,Loss3Data23.positive,Loss3Data23.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link23
