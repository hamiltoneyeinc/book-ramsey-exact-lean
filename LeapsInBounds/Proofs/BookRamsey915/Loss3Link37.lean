module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data37

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link37
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -243179862723, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2364490275535, 89062350927027, -4867686330332, -5570206998005, 0, -1392942610539, 0, 0, -3101851851852, 825503880, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 41147803343012, -9825053011283, -810455576045, 90547463, -203389148410, -6467676, -6467676, 1085201087842, 793499238, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 25743387609717, -14863774170480, -326040771666, 12617869432, -81781499641, -901276388, -901276388, 47553193991, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2344939910752, -50000000000000, 16666666666667, -14586342644214, 8521491949739, -3333333333333, 0, 1851851851852, 2306658539365, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99512735477035, -10738079016835, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99512735477035, -10738079016835, -132770581109, -352676350552, 51651035946, -29167130971, -2415644564, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99519892249808, -10738255033557, -131578784099, -352753962663, 51718186837, -29123443004, -2383639922, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99534031836522, -10738255033557, -137876431606, -353117572431, 62195614561, -29208326403, -2522186673, 0, 0⟩ else
    ⟨-99517863653106, -10737843957586, -134804201547, -352534928224, 64621110545, -29367841314, -2609675115, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -217911083817, 12084835775, -8349092930, 22890707278, -323752611, -513719863, -15953512, -131430875⟩, -32857719, -44682752458, 0, 0, 0, 0, 0, 0, 0, 705352701103, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 3777244364⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨88271353, 11001045, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨305803456, 11001045, 0⟩ else
    ⟨49738629, 0, 14691203⟩

def rate : Rate := ⟨raw, Loss3Data37.form, 2116366228740, 10738079016835, prices, 0, 87961807⟩

def mass (_j : Axis) : ℤ :=
  -9700923981937
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -25000000000000 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -24973219053023 else if k = 1 then -24973219053023 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4223813065900 else if t = 1 then -4653077995574 else if t = 2 then -4967460650485 else -6031952982146) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4457280166620 else if t = 2 then 9090909090909 else 14573572162658) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 237815240574 else 3223116047000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -24802604211 else if t = 1 then -217303783205 else if t = 2 then -356550524328 else 50891832183) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -849411261135) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1766221679075) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -1754283527243))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7248127991925 else if i = 1 then -1330514890608 else if i = 2 then 7142857142857 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else -2937052939694) else (if t = 2 then 0 else -1914949658851))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 0, 0, 795070342, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -25515121436648 else if m = 1 then -179724335199537 else if m = 2 then -179724335199537 else if m = 3 then -74314608442027 else if m = 4 then -177385364980753 else if m = 5 then -71777105915097 else if m = 6 then -71777105915097 else -64252826177774)
def low (j : Axis) : ℤ :=
  (if j = 0 then -171176046681456 else if j = 1 then -171176046681456 else -184597348832763)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 644867709490 else if t = 1 then 3311308907112 else if t = 2 then 5607876267161 else 797485357966) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12071770442156 else if t = 2 then 15978548738979 else 19576834085331) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 17011728571894 else 24561418829242) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 46831592209090))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 1702259039061 else if e = 1 then -31631074294272 else if e = 2 then -31631074294272 else -31631074294272) else -31631074294272) else if i = 1 then (if a = 0 then (if e = 0 then 16421343078163 else if e = 1 then 37461189420476 else if e = 2 then 6758554933224 else 6758554933224) else (if e = 0 then 77358594310601 else if e = 1 then 106758554933224 else if e = 2 then 6758554933224 else 6758554933224)) else if i = 2 then (if a = 0 then (if e = 0 then 14773369923103 else if e = 1 then 18688509017298 else if e = 2 then 22603648111493 else 41895130519123) else (if e = 0 then 33099772778007 else if e = 1 then 45401807099488 else if e = 2 then -58104869480877 else 41895130519123)) else (if a = 0 then 145249057940626 else (if e = 0 then 11915724607293 else if e = 1 then 19071430803729 else if e = 2 then 145249057940626 else 45249057940626)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -79778718813724 else -108602672134580) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -108602672134580) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data37.points
  intervals := ⟨Loss3Data37.negative,Loss3Data37.positive,Loss3Data37.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link37
