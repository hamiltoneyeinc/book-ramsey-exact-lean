module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data27

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link27
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 8. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -1920923504549, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, 25577178631463, -5168923444299, -5941951015192, 17507328170, -1552766117249, -1750732817, 0, -3101851851852, 814289048, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -5703044346179, -10404579184519, -1001060366865, 36765389156, -382195719394, -2626099225, -2626099225, -5228580889529, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 23713854565798, -16666666666667, 1279391230162, 72325844125, 123178848909, -5166131723, -5166131723, -152229074086, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2452478323298, -50000000000000, 16666666666667, -15363235415146, 1635868182178, -3333333333333, 1750732817, 1851851851852, -1203207615735, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98578250936152, -7661399255393, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98578250936152, -7661399255393, -2292757740766, -563111118373, -3841463900, -51413641666, -3627598062, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98583662419300, -7661755067320, -2293574749884, -563679796870, 1507864018, -51508386265, -3688675423, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-98685290552300, -7669299672572, -2364467352591, -566225711237, 98354815658, -50642135564, -5139281190, 0, 0⟩ else
    ⟨-100000000000000, -7819191959793, -2309811988950, -626773903258, 516656286698, -19641987509, -13205807642, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2016861457698, -155727438078, -30993731655, -11177402585, 34179742242, -1817345738, -797931246, 157506185, -142434573⟩, 1416172275, -44682752458, 0, 0, 0, 0, 0, 0, 0, 1064333212330, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 1922174349⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨39119223, 22238245, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨666807733, 493776074, 0⟩ else
    ⟨2300698225, 9862044025, 0⟩

def rate : Rate := ⟨raw, Loss3Data27.form, 16299807321587, 7661399255393, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -19992997068732 else if j = 1 then -20000000000000 else -20000000000000)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then 7002931268 else 7002931268)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -31906855575368 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -31906855575368 else if k = 1 then -48638917293312 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -3134149330820 else if t = 1 then -82876171865 else if t = 2 then 7049950884697 else 4423435243846) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3113238382041 else if t = 2 then 9090909090909 else 12355915018258) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1647310756046 else 8069328228637) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -242735351227 else if t = 1 then -185816396770 else if t = 2 then -75643004444 else 1986398927366) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -586350741542) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2645280081738) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7516917239832 else if i = 1 then -1595818960681 else if i = 2 then -5999447303209 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 3378479770494) else (if t = 2 then 0 else -1722477188376))

def dual : Dual := ⟨rate, mass, red, seen, -1361082706688, pack, adj, cn, eq, mix, 0, 8641765811, 1844337711, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -202620168389723 else if m = 1 then -222115348445867 else if m = 2 then -221211167406548 else if m = 3 then -94713321118168 else if m = 4 then -221211167406548 else if m = 5 then -94713321118168 else if m = 6 then -93955808880389 else -17467048991396)
def low (j : Axis) : ℤ :=
  (if j = 0 then -119055157891398 else if j = 1 then -111361818995460 else -111361818995460)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 6311119131906 else if t = 1 then 6257460167111 else if t = 2 then 8667053075968 else -14297645028462) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12711064469042 else if t = 2 then 16975455907793 else 16720733121330) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 18442181140462 else 36300837886855) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99314142180314))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 13446464531843 else if e = 1 then -19886868801490 else if e = 2 then -19886868801490 else -19886868801490) else -19886868801490) else if i = 1 then (if a = 0 then (if e = 0 then 17536029487680 else if e = 1 then 46641008284814 else if e = 2 then -7371782815175 else -7371782815175) else (if e = 0 then 14841453554573 else if e = 1 then 45365907178404 else if e = 2 then -7371782815175 else -7371782815175)) else if i = 2 then (if a = 0 then (if e = 0 then 16022709232711 else if e = 1 then 55158981594535 else if e = 2 then 94733561973638 else 35095559627340) else (if e = 0 then -14904440372660 else if e = 1 then 25870460824501 else if e = 2 then -64904440372660 else 35095559627340)) else (if a = 0 then 144804052076423 else (if e = 0 then 11470718743090 else if e = 1 then 40025074629825 else if e = 2 then 144804052076423 else 44804052076423)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -103033565501202 else -103033565501202) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -136189790723191) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data27.points
  intervals := ⟨Loss3Data27.negative,Loss3Data27.positive,Loss3Data27.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link27
