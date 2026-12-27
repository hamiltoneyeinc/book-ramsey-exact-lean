module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data25

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link25
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 6. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -1503859662750, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨1699758992879, 89491627836194, -6124589434498, -5270673524642, 465721934677, -1288271920164, -12561859088, 0, -1128031684017, 6379427229, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -7560890248781, -10993359055654, -1527927631545, 330280699921, -270132719385, -23591478566, -23591478566, -4948812857253, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 15372920183014, -16666666666667, -1316019378846, 331860269514, -276040732643, -23704304965, -23704304965, -481821057032, 0, 0, 0, 0, 0, 0⟩ else
    ⟨870403968495, -50000000000000, 16666666666667, -14594299196333, 3098034487355, -3333333333333, 22059238956, 1851851851852, -928728989387, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99929167467424, -2531911826332, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99934309241200, -2532549565715, 73321310684, -161720521663, -287224673186, -91821202868, -5929263140, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99943569466736, -2532376425015, 78968507533, -161709860763, -291902857810, -91974866110, -5830765455, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, -2535198362350, 48480817083, -163063777556, -246075250223, -91969807762, -6465668171, 0, 0⟩ else
    ⟨-99929167467424, -2531911826332, 88245237421, -160490065720, -216495654665, -92815533670, -7363005065, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040135260073, -51667632219, 2231052061, -3296626384, -6479828635, -1877567658, -114466873, -2788855, 15306979⟩, -597495458, -44682752458, 0, 0, 0, 0, 0, 0, 0, -242775764055, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨551771228, 0, 12365475⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 39858711, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨163941114, 29037418, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨682074399, 205408501, 0⟩ else
    ⟨0, 0, 0⟩

def rate : Rate := ⟨raw, Loss3Data25.form, 34129501041973, 2531911826332, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -12152976649817 else if j = 1 then -12165234566699 else -12165234566699)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then 12257916882 else 12257916882)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -31132508854567 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -31132508854567 else if k = 1 then -47887230979172 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5310498528447 else if t = 1 then 846605870895 else if t = 2 then 5789129979690 else 4964959638554) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4703328687778 else if t = 2 then 9090909090909 else 13047205250348) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 583083721254 else 7646575046472) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 192534488298 else if t = 1 then -175750459946 else if t = 2 then -490780970320 else 877140828107) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -525236315500) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2254134998973) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3692772136292))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7368603330470 else if i = 1 then 2500000000000 else if i = 2 then -4907281007572 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -723820167835) else if i = 2 then (if t = 2 then 0 else 3119020244357) else (if t = 2 then 0 else -1388334585881))

def dual : Dual := ⟨rate, mass, red, seen, -2112769020828, pack, adj, cn, eq, mix, 0, 0, 2915382727, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -225334904017504 else if m = 1 then -196658382797942 else if m = 2 then -195606023133612 else if m = 3 then -102663993935222 else if m = 4 then -195606023133612 else if m = 5 then -102663993935222 else if m = 6 then -101333234454078 else -56550616334719)
def low (j : Axis) : ℤ :=
  (if j = 0 then -145237206515648 else if j = 1 then -145349586826029 else -145349586826029)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5005896695748 else if t = 1 then 5292475304799 else if t = 2 then 12395591265164 else -2379672788888) else if i = 1 then (if t = 0 then 0 else if t = 1 then 11653087680666 else if t = 2 then 15693353119439 else 15147309291370) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 17545677139978 else 32178811048598) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000001866))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 10527017639250 else if e = 1 then -22806315694083 else if e = 2 then -22806315694083 else -22806315694083) else -22806315694083) else if i = 1 then (if a = 0 then (if e = 0 then 15684570107980 else if e = 1 then 38232655256977 else if e = 2 then 1113872400796 else 1113872400796) else (if e = 0 then 76377220689914 else if e = 1 then 101113872400796 else if e = 2 then 1113872400796 else 1113872400796)) else if i = 2 then (if a = 0 then (if e = 0 then 15248778203449 else if e = 1 then 49433406939308 else if e = 2 then 83794146591045 else 32445335355180) else (if e = 0 then -17554664644820 else if e = 1 then 18906586110863 else if e = 2 then -67554664644820 else 32445335355180)) else (if a = 0 then 81149794555706 else (if e = 0 then -1210175402028 else if e = 1 then 20432894861411 else if e = 2 then 81149794555706 else -18850205444294)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -108748698660330 else -108748698660330) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -136017715092591) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data25.points
  intervals := ⟨Loss3Data25.negative,Loss3Data25.positive,Loss3Data25.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link25
