module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data0

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link0
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 4_2_0_1_1_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨2, 4, 0, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-781200238634, 0, 0, 0, 0, 759828270302, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2306141657875, 22876229406685, -6884890016874, -6403860433327, 548556836807, -1300437283890, -10914647568, 0, -2429203879995, 9180697341, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 37740392371457, -12002022188909, -1904595065984, 420068006786, -142897708149, -30004857628, -30004857628, -1640743193877, 3791853678, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 23771314484165, -16666666666667, -4557462610211, 447770020639, -205798606325, -31983572903, -31983572903, -1827585846672, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-4545454545455, -50000000000000, 25000000000000, -50000000000000, 25000000000000, 756136907772, 4723255599, 2083333333333, -5555555555556, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, -7363781084082, -33940005471720, -6500877279643, -1845550925288, 26071654505, 1622334495698, -5482172426377, 4779770882, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-98868594919694, -10399693397750, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-98868594919694, -10399693397750, -182629304179, -359875054931, -67307432070, -54573237842, -3723373556, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-98878822266023, -10400609545634, -180649680365, -360058291531, -60541287530, -54571247704, -3791853678, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99067046673834, -10406958284341, -321728461837, -359588929172, 83504981282, -52319298385, -6053486415, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-99574280296090, -10414698970797, 30567267646, -438343574382, 298501837454, -31747194117, -11648715754, 0, 0⟩ else
    ⟨-100000000000000, -10526315789474, -164401712423, -395828116649, 230380550017, -35454340496, -8712974004, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2019134921526, -212063943767, 4853971564, -6907015208, 22536181166, -1691617486, -567484400, 110954134, -108429290⟩, -6104851162, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 535009574⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨43706216, 57259243, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨2151978554, 454055412, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨8995429903, 937848315, 0⟩ else
    ⟨1700185339, 7913899483, 0⟩

def rate : Rate := ⟨raw, Loss3Data0.form, 6327821323050, 10399693397750, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -33333333333333 else if j = 1 then -33333333333333 else 11519862719126)
def red (j : Axis) : ℤ :=
  (if j = 0 then -32183535859946 else if j = 1 then -32183535859946 else -753610168488)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -26286252651661 else -27231834433962) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -27231834433962) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then (if e = 1 then 0 else if e = 2 then 0 else 100000000000000) else (if e = 1 then 0 else if e = 2 then 0 else 3140303173859))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1006778964693 else if t = 1 then -3704585593476 else if t = 2 then -8333333333333 else -8823358413076) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4145607477685 else if t = 2 then 8333333333333 else 15395774001551) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 27538939437 else 1733966270763) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -85086901816))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -46411695303 else if t = 1 then -171933781394 else if t = 2 then -262383735481 else -772241335774) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -826446280992 else -1149846841203) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -1512872908106) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -728398930720))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 2222222222222 else if i = 2 then 5000000000000 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then -4166666666667 else if i = 1 then (if t = 2 then 339679154692 else 794760618684) else if i = 2 then (if t = 2 then -414569452350 else 44480352684) else (if t = 2 then -302716809469 else 203200084124))

def dual : Dual := ⟨rate, mass, red, seen, 7047080681672, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -80207594584751 else if m = 1 then -178124093315065 else if m = 2 then -178124093315065 else if m = 3 then -62810956599201 else if m = 4 then -176882573493731 else if m = 5 then -73530609683677 else if m = 6 then -73530609683677 else -77019052788798)
def low (j : Axis) : ℤ :=
  (if j = 0 then -137212893810159 else if j = 1 then -137212893810159 else -173243465790578)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1206704077878 else if t = 1 then 715482617521 else if t = 2 then 371675480046 else 5480167743251) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11701749135786 else if t = 2 then 16231346204754 else 23186443797827) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 19198737222188 else 21444784264340) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 21843806501198))
def lh (i : ℤ) (j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if j = 0 then (if a = 0 then (if e = 0 then -3799141351510 else if e = 1 then -53799141351510 else if e = 2 then -53799141351510 else 46200858648490) else -53799141351510) else if j = 1 then (if a = 0 then (if e = 0 then -3799141351510 else if e = 1 then -53799141351510 else if e = 2 then -53799141351510 else 46200858648490) else -53799141351510) else (if a = 0 then (if e = 0 then -5318797892114 else if e = 1 then -100000000000001 else if e = 2 then -100000000000001 else -96859696826142) else -100000000000001)) else if i = 1 then (if j = 0 then (if a = 0 then (if e = 0 then 5014678172250 else if e = 1 then 36743061557662 else if e = 2 then -44985321827750 else 55014678172250) else (if e = 0 then 15647003915665 else if e = 1 then -144985321827750 else if e = 2 then -44985321827750 else -44985321827750)) else if j = 1 then (if a = 0 then (if e = 0 then 5014678172250 else if e = 1 then 36743061557662 else if e = 2 then -44985321827750 else 55014678172250) else (if e = 0 then 15647003915665 else if e = 1 then -144985321827750 else if e = 2 then -44985321827750 else -44985321827750)) else (if a = 0 then (if e = 0 then 12842597900903 else if e = 1 then 16933662772855 else if e = 2 then -83066337227145 else -79926034053286) else (if e = 0 then 16933662772855 else if e = 1 then 15319284141958 else if e = 2 then -83066337227145 else -83066337227145))) else if i = 2 then (if j = 0 then (if a = 0 then (if e = 0 then -2216869363411 else if e = 1 then 32944932116237 else if e = 2 then 68153403768279 else 189930139366066) else (if e = 0 then 39930139366066 else if e = 1 then 100275066196382 else if e = 2 then -10069860633934 else 89930139366066)) else if j = 1 then (if a = 0 then (if e = 0 then -2216869363411 else if e = 1 then 32944932116237 else if e = 2 then 68153403768279 else 189930139366066) else (if e = 0 then 39930139366066 else if e = 1 then 100275066196382 else if e = 2 then -10069860633934 else 89930139366066)) else (if a = 0 then (if e = 0 then 8445418910665 else if e = 1 then 14826840698242 else if e = 2 then 21233421403743 else -58577045852971) else (if e = 0 then 38282650973170 else if e = 1 then 38282650973170 else if e = 2 then -161717349026830 else -61717349026830))) else (if j = 0 then (if a = 0 then (if e = 0 then 177081514442015 else if e = 1 then 177081514442015 else if e = 2 then 177081514442015 else 277081514442015) else (if e = 0 then 27081514442015 else if e = 1 then 86605043665145 else if e = 2 then -22918485557985 else -22918485557985)) else if j = 1 then (if a = 0 then (if e = 0 then 177081514442015 else if e = 1 then 177081514442015 else if e = 2 then 177081514442015 else 277081514442015) else (if e = 0 then 27081514442015 else if e = 1 then 86605043665145 else if e = 2 then -22918485557985 else -22918485557985)) else (if a = 0 then (if e = 0 then 20270539600650 else if e = 1 then 20270539600650 else if e = 2 then 20270539600650 else 23410842774509) else (if e = 0 then 20270539600650 else if e = 1 then 17861934271357 else if e = 2 then 15365724401447 else -179729460399350))))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then 6812361463744 else -156396714545200) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -156396714545200) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data0.points
  intervals := ⟨Loss3Data0.negative,Loss3Data0.positive,Loss3Data0.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link0
