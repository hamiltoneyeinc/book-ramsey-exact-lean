module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data42

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link42
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 5. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨2990072206376, 0, 0, 0, 0, -708819362953, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-1132489139838, 88762300483730, -6840452495683, -4366348443283, 0, -874965950335, 0, 0, -1002092771369, 4066568528, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨3416694218249, 8543429665774, -14194859046623, -1745977246167, 474108211867, -166173052398, -33864872276, -33864872276, 698176068517, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -15769922727801, -16666666666667, -4347126643730, 576695632926, -789297502475, -41192545209, -41192545209, -1497115094990, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-3416812928487, -50000000000000, 16666666666667, -10047511497018, -4449256733982, -2607513606580, 0, 1851851851852, -5000000000000, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-68549534287499, 9987897783117, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-68559923240271, 9989186335399, -3011229392949, -123589016380, -1503134656813, -246926965365, -9300327283, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-68630703995992, 9977830222374, -2966624209338, -125043172477, -1764084247798, -238002207215, -5233758755, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-71272771194440, 9831152903189, -4908545577467, -142581960828, 427636651500, -207554837082, -39098631031, 0, 0⟩ else
    ⟨-100000000000000, 6138877398724, -2625046659194, -400832767710, 1723540823682, 77585497753, -39098631031, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1594550984495, 219148061909, 18231067878, -22892525598, -18236763701, -4213940847, -797931246, 809601077, 635100660⟩, -3857264307, -44682752458, 0, 0, 0, 0, 0, 0, 0, -562670589676, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨54364748017, 0, 46897328152⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 80534518⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 629222546, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨22453558654, 9796554995, 0⟩ else
    ⟨6426751744, 240563774025, 0⟩

def rate : Rate := ⟨raw, Loss3Data42.form, 24774840599739, -9987897783117, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -3027643620110 else if j = 1 then -3793024659240 else -4558405698370)
def red (j : Axis) : ℤ :=
  (if j = 0 then -1530762078260 else if j = 1 then -765381039130 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -27961565513022 else -27961565513022) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -27961565513022) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -6752312572233 else if t = 1 then 1502903322973 else if t = 2 then 3810174530906 else 5664083578424) else if i = 1 then (if t = 0 then 0 else if t = 1 then 5882352941176 else if t = 2 then 9090909090909 else 13226308219516) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 600351104385 else 7517708816252) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 752448073171 else if t = 1 then -105041787540 else if t = 2 then -909277210381 else -899229903264) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -589926786711) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1514846362552) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3366342816188))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8095195889573 else if i = 1 then 2500000000000 else if i = 2 then 7142857142857 else 4800215137778)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -849759080483) else if i = 2 then (if t = 2 then 0 else -2550027920369) else (if t = 2 then 0 else -574673197182))

def dual : Dual := ⟨rate, mass, red, seen, 5754458339877, pack, adj, cn, eq, mix, 0, 0, 2616879377, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -285114793376445 else if m = 1 then -224281385430466 else if m = 2 then -224281385430466 else if m = 3 then -148249999403428 else if m = 4 then -222680421752397 else if m = 5 then -144164396799198 else if m = 6 then -144164396799198 else -152630460669847)
def low (j : Axis) : ℤ :=
  (if j = 0 then -132701802069575 else if j = 1 then -134997945186971 else -130330145167181)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -19563649902446 else if t = 1 then 2783181963926 else if t = 2 then 14655881186767 else 15942904920151) else if i = 1 then (if t = 0 then 0 else if t = 1 then 9999863801348 else if t = 2 then 13832209906147 else 14664300975839) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 16713999803828 else 24514679204010) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999999964))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 4961735540671 else if e = 1 then -28371597792662 else if e = 2 then -28371597792662 else -28371597792662) else -28371597792662) else if i = 1 then (if a = 0 then (if e = 0 then 11475248354617 else if e = 1 then 34979170952786 else if e = 2 then -8093795143996 else -8093795143996) else (if e = 0 then 73008669039017 else if e = 1 then 91906204856004 else if e = 2 then -8093795143996 else -8093795143996)) else if i = 2 then (if a = 0 then (if e = 0 then 12135103749559 else if e = 1 then 33742515842590 else if e = 2 then 55405588585983 else 17250000198339) else (if e = 0 then -2779035859330 else if e = 1 then 14221989452519 else if e = 2 then -82749999801661 else 17250000198339)) else (if a = 0 then 98231224199429 else (if e = 0 then -35102109133904 else if e = 1 then -9768110158630 else if e = 2 then 98231224199429 else -1768775800571)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -102296143117236 else -165002054817392) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -165002054817392) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data42.points
  intervals := ⟨Loss3Data42.negative,Loss3Data42.positive,Loss3Data42.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link42
