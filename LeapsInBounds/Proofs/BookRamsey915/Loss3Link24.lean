module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data24

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link24
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 5. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-3981200292890, 0, 0, 0, 0, 1340992306122, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨956475516988, 86337409861081, -7410875377439, -4977967235501, 266533936014, -1120770584475, -26653393601, 0, -774363973794, 17769687174, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -19443486984626, -14258051317651, -3308046683395, 559721265630, -435703133627, -39980090402, -39980090402, -5667902706059, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -7836663928733, -16666666666667, -4042120271952, 636844817513, -801649475289, -45488915537, -45488915537, -2567363982171, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-4309273383844, -50000000000000, 16666666666667, -2982073290360, -4746326262091, -331218942958, 26653393601, 1851851851852, -5000000000000, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-65076177957325, -3880396728962, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-65088876343383, -3878821735343, -3027627206082, -549510101275, -1479881320249, -264046938414, -9795910948, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-65161113093149, -3890931319452, -2977265342499, -551890008317, -1764084247798, -254349294045, -5352920575, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-67750705096819, -4049679488969, -4823009921296, -583735400620, 464839580066, -229623095458, -39098631031, 0, 0⟩ else
    ⟨-100000000000000, -8176887867192, -2358652517986, -723254783353, 1035533843222, 38673795057, -18679617376, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1501857616978, -63645885851, 15408601986, -29775517040, -18279367112, -5133017868, -797931246, 809601077, 635100660⟩, -1961347244, -44682752458, 0, 0, 0, 0, 0, 0, 0, 144257846983, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨36511529634, 0, 47609270142⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 98437101⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 658411906, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨20148998261, 10580172500, 0⟩ else
    ⟨4359419088, 268530696139, 0⟩

def rate : Rate := ⟨raw, Loss3Data24.form, 24884753286271, 3880396728962, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -19893386425594 else if j = 1 then -20000000000000 else -20000000000000)
def red (j : Axis) : ℤ :=
  (if j = 0 then 0 else if j = 1 then 106613574406 else 106613574406)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -27819268170477 else -27819268170477) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -43999503624009) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1091028686311 else if t = 1 then -1950065881833 else if t = 2 then -7692307692308 else -13789258228187) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4776606820913 else if t = 2 then 9090909090909 else 14188562392066) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 1776538140498 else 9649788262243) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 578034321316 else if t = 1 then -77835713350 else if t = 2 then -680451310146 else -533855047868) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -603794948660) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -1477511815567) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3360476912370))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 2500000000000 else if i = 2 then -6365923839420 else 1489631507152)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4091126203337) else if i = 1 then (if t = 2 then 0 else -1077487878058) else if i = 2 then (if t = 2 then 0 else 3842704247808) else (if t = 2 then 0 else 559429415315))

def dual : Dual := ⟨rate, mass, red, seen, 6000496375991, pack, adj, cn, eq, mix, 0, 0, 2676460287, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 55407361074624 else if m = 1 then -216290521985406 else if m = 2 then -215945497741522 else if m = 3 then -121019355241351 else if m = 4 then -215945497741522 else if m = 5 then -121019355241351 else if m = 6 then -119699870585155 else -60406021738393)
def low (j : Axis) : ℤ :=
  (if j = 0 then -68045023641010 else if j = 1 then -53381995432041 else -53381995432041)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -15028892354214 else if t = 1 then -1670120338691 else if t = 2 then 3481897807415 else -1105838214444) else if i = 1 then (if t = 0 then 0 else if t = 1 then 10983082337906 else if t = 2 then 15354488605163 else 16344357155285) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 18870240453654 else 25696871766393) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999999984))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -9386946142854 else if e = 1 then -42720279476187 else if e = 2 then -42720279476187 else -42720279476187) else -42720279476187) else if i = 1 then (if a = 0 then (if e = 0 then 8507831977250 else if e = 1 then 34221556701888 else if e = 2 then -5430173995632 else -5430173995632) else (if e = 0 then 74476780016992 else if e = 1 then 94569826004368 else if e = 2 then -5430173995632 else -5430173995632)) else if i = 2 then (if a = 0 then (if e = 0 then 4588024856069 else if e = 1 then 48547853000477 else if e = 2 then 93480543571154 else 26326881585711) else (if e = 0 then -23673118414289 else if e = 1 then 15152462205992 else if e = 2 then -73673118414289 else 26326881585711)) else (if a = 0 then 118597583580400 else (if e = 0 then -14735749752933 else if e = 1 then 20325017198616 else if e = 2 then 118597583580400 else 18597583580400)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -78641500310209 else -78641500310209) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -136665997632442) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data24.points
  intervals := ⟨Loss3Data24.negative,Loss3Data24.positive,Loss3Data24.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link24
