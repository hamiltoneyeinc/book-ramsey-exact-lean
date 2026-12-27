module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data9

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link9
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 48573198054, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4243436614456, 50150867367888, -6790594648605, -6901505833996, 34500104823, -1828776553804, -3450010482, 0, -1703279491728, 1727528279, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -806005194678, -13540097203116, -1522358111060, 36295013078, -584797217440, -2592500934, -2592500934, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, -6498510188915, -10848876012461, -55272367198, -3030303030303, -4433730791, 7883741274, -4166666666667, 0, 2805975846, 0, 0, 0, 0⟩ else
    ⟨3527358513746, -50000000000000, 16666666666667, -50000000000000, 2618517711524, -1080279401947, 3450010482, 1851851851852, -696496854530, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99858934292607, -10738135468097, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99858934292607, -10738135468097, -127465649174, -351614112240, 47333626955, -28068850183, -2228597155, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99861645804856, -10738255033557, -126027906295, -351674029109, 47843141028, -28096909329, -2226074117, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99867420034462, -10737131324801, -124489209204, -352048904452, 49757982329, -28267938599, -2239723128, 0, 0⟩ else
    ⟨-99866653856883, -10737680557247, -123819165507, -351897547883, 48120430839, -28203837691, -2218485316, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -218788549923, 3947357449, -7437377684, 17019760637, -580636327, -367519156, 10536863, -103778533⟩, 2089529825, -44682752458, 0, 0, 0, 0, 0, 0, 0, 641128035798, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 1093532615⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 14246158, 6773317⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 1510994, 64269950⟩ else
    ⟨0, 15704828, 44136756⟩

def rate : Rate := ⟨raw, Loss3Data9.form, 1970035202903, 10738135468097, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -47563864720172 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -47563864720172 else if k = 1 then -47563864720172 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -4942211808669 else if t = 1 then -8333333333333 else if t = 2 then -8333333333333 else -24103275424288) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4456711152006 else if t = 2 then 12500000000000 else 30685688214271) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 3782033867314 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 118877144342 else if t = 1 then -90444432059 else if t = 2 then -150180885002 else 2964948974746) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1035777036746) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 3653791471339))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 2941176470588 else if i = 2 then -6428791087002 else -7501147456393)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else -148572360124) else if i = 2 then (if t = 2 then 0 else 4401598158630) else (if t = 2 then 0 else 2240897023065))

def dual : Dual := ⟨rate, mass, red, seen, -2436135279828, pack, adj, cn, eq, mix, 17747882525, 0, 1113037058, 8314737822910, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -203417864391279 else if m = 1 then -287180791755350 else if m = 2 then -287180791755350 else if m = 3 then -86837245960379 else if m = 4 then -287180791755350 else if m = 5 then -86837245960379 else if m = 6 then -86837245960379 else -259757419033952)
def low (_j : Axis) : ℤ :=
  -134105893917703
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -3090805752892 else if t = 1 then 1078631220660 else if t = 2 then 1758058712813 else -38835775860018) else if i = 1 then (if t = 0 then 0 else if t = 1 then 14517322281712 else if t = 2 then 19228502303000 else 30547636749593) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 22733933295590 else 80679265314986) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -45612557038422))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -340012386378 else if e = 1 then -33673345719711 else if e = 2 then -33673345719711 else -33673345719711) else -33673345719711) else if i = 1 then (if a = 0 then (if e = 0 then 14963968601047 else if e = 1 then 40559171314360 else if e = 2 then -29060263918340 else -29060263918340) else (if e = 0 then 42961641736095 else if e = 1 then 70939736081660 else if e = 2 then -29060263918340 else -29060263918340)) else if i = 2 then (if a = 0 then (if e = 0 then 8450193895454 else if e = 1 then 49793398828776 else if e = 2 then 91470901394688 else 37720918013394) else (if e = 0 then -1303162881877 else if e = 1 then 42696569795144 else if e = 2 then -62279081986606 else 37720918013394)) else (if a = 0 then (if e = 0 then 80080860322367 else if e = 1 then 80080860322367 else if e = 2 then 80080860322367 else -19919139677633) else (if e = 0 then -53252473010966 else if e = 1 then 80080860322367 else if e = 2 then -19919139677633 else -19919139677633)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -132947053040186 else -132947053040186) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -132947053040186) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data9.points
  intervals := ⟨Loss3Data9.negative,Loss3Data9.positive,Loss3Data9.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link9
