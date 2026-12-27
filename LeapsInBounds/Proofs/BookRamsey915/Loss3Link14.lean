module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data14

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link14
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 5. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨3478638222382, 0, 0, 0, 0, 479250709970, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2142124572922, 15371175414976, -6524619616594, -5270353748125, 197001891590, -1307293897974, -19700189159, 0, -2594567608327, 9470810524, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -18774126863433, -25000000000000, -4667506864221, 14874737735864, -1048390186721, -97897451221, -97897451221, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, -16318650748119, -9415318816732, 79898231848, -2369096107585, -26449831414, 46150020573, -4166666666667, 0, 0, 0, 0, 0, 0⟩ else
    ⟨220733209507, -50000000000000, 16666666666667, -19494491423609, 6831583436579, -1879436745790, 19700189159, 1123979373032, 1886320637110, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-96985117360422, 10607338278054, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-96985117360422, 10607338278054, 898840001613, 405134916689, -559496552786, -98500945795, -5665391579, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-97039160854841, 10604689246771, 887600119963, 406477209297, -529128008978, -97897451221, -6044675635, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-98850984923916, 10465517706151, -638282567205, 403071101832, 973849072145, -41755515992, -33277588176, 0, 0⟩ else
    ⟨-100000000000000, 10328883459687, 1062955914834, 163432117685, 1050773850772, 5952462307, -39098631031, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2000829259218, 219148061909, 49453537112, 8590336895, 14821595310, -3887460337, -797931246, 420185268, 39343283⟩, 9835821, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 8182297219⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 292253136, 126688681⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 11663937692, 2800151948⟩ else
    ⟨0, 20387304700, 2983878552⟩

def rate : Rate := ⟨raw, Loss3Data14.form, 11905596588144, -10607338278054, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -15037964095759
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -42857142857143 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -42857142857143 else if k = 1 then -42857142857143 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -9144835891737 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -21968019860427) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4472092570222 else if t = 2 then 11902602870874 else 24054417573343) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 6728338019264 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1133239533871 else if t = 1 then 159113539630 else if t = 2 then -665427331153 else 1678109406290) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1039171388979) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 1865994479171))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -223390817417 else if i = 2 then -7428649505380 else 6741047072348)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 5145720816127) else (if t = 2 then 0 else -1066404864100))

def dual : Dual := ⟨rate, mass, red, seen, -7142857142857, pack, adj, cn, eq, mix, 312789048248, 0, 3022337817, 7847469707572, -15501793428427, -15080528805095, -16666666666667, 28656615785562⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -310064264909533 else if m = 1 then -310919225230471 else if m = 2 then -310919225230471 else if m = 3 then -137186137570177 else if m = 4 then -310919225230471 else if m = 5 then -137186137570177 else if m = 6 then -137186137570177 else -390290225445046)
def low (_j : Axis) : ℤ :=
  -199999999998222
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -29464227880646 else if t = 1 then -3026977435129 else if t = 2 then 6733552465110 else -24690926541588) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12431391658426 else if t = 2 then 18069757618241 else 26381583067902) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 26442677049706 else 81057124959372) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000001334))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -3354754969790 else if e = 1 then -36688088303123 else if e = 2 then -36688088303123 else -36688088303123) else -36688088303123) else if i = 1 then (if a = 0 then (if e = 0 then 13026924923212 else if e = 1 then 39435247371579 else if e = 2 then -36973075076788 else -36973075076788) else (if e = 0 then 4941096565817 else if e = 1 then 37553909012298 else if e = 2 then -36973075076788 else -36973075076788)) else if i = 2 then (if a = 0 then (if e = 0 then 15482056387157 else if e = 1 then 37621872025918 else if e = 2 then 59761687664679 else 20937954143286) else (if e = 0 then -29062045856714 else if e = 1 then 1158994069647 else if e = 2 then -79062045856714 else 20937954143286)) else (if a = 0 then (if e = 0 then 36569924851637 else if e = 1 then 36569924851637 else if e = 2 then 36569924851637 else -63430075148363) else (if e = 0 then -64462856593988 else if e = 1 then 36569924851637 else if e = 2 then -63430075148363 else -63430075148363)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -99999999999184 else -99999999999184) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -99999999999184) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data14.points
  intervals := ⟨Loss3Data14.negative,Loss3Data14.positive,Loss3Data14.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link14
