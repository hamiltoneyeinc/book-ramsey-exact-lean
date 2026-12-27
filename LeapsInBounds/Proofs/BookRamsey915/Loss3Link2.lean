module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data2

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link2
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_0_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-4002253857986, 0, 0, 0, 0, -1693527540091, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨4347826086957, -17127869261867, -2830967561415, -6454758157588, 57485566598, -1651936026936, -5748556660, 0, -1559738806854, 5223670367, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-4347826086957, 50000000000000, -6838528148418, 862595291812, 691850199098, 139155847875, 0, 0, -6250000000000, 2360130699, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-4347826086957, 32747009616748, -11159074596975, -11662254270742, 692152476437, -3030303030303, 0, 0, -1549054648230, 2377795472, 0, 0, 0, 0, 0⟩ else
    ⟨-3476250915410, -50000000000000, 16666666666667, -18090696490498, 11062025730822, -3333333333333, 684931506849, 988921757044, 2163783525387, 0, 38472454574, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-38115390934530, -10513870221352, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-38213522627747, -10526041594154, -130780156300, -345848365652, 47790923525, -28742783299, -2349392037, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-38219029547239, -10526315789474, -130094591089, -345925099549, 50449188781, -28717018840, -2360130699, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-38224333266833, -10525585826866, -130299561534, -346076238219, 52458165530, -28833525095, -2377795472, 0, 0⟩ else
    ⟨-38214846893651, -10525974202426, -132220419917, -345704050991, 66531016248, -28979410955, -2656280100, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-779082800300, -214417750051, 233217456, -7300035510, 18726040154, -665251113, -385134885, 27967298, -121780371⟩, 764079118, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 462529304⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 760710800, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 790624053, 12776045⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 788369774, 56144430⟩ else
    ⟨0, 763737622, 7238805⟩

def rate : Rate := ⟨raw, Loss3Data2.form, 2008382079640, 10513870221352, prices, 0, 95197272⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -3713688631006 else if j = 1 then -3713688631005 else -3713688631006)
def red (_j : Axis) : ℤ :=
  -77863372689
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -25000000000000 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -25000000000000 else if k = 1 then -25000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 7775162027828 else if t = 1 then 4748246613099 else if t = 2 then 563260053807 else 25000000000000) else if i = 1 then (if t = 0 then 0 else if t = 1 then 1625037515003 else if t = 2 then 8194579109704 else 25000000000000) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 11047079303959 else 28325839870773) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -754581633969 else if t = 1 then 336058263659 else if t = 2 then 4267008042373 else 734482085207) else if i = 1 then (if t = 0 then 0 else if t = 1 then 126976101157 else if t = 2 then 892857142857 else 1388888888889) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -1562500000000 else 34872203999) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -2447552447552))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -5729262055846 else if i = 1 then -934313234065 else if i = 2 then -10000000000000 else 741888364464)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 5946009749806) else (if t = 2 then 0 else -289313554357))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 493544816080, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 202515756925934 else if m = 1 then 8360728192790 else if m = 2 then 8360728192790 else if m = 3 then 255345818245507 else if m = 4 then 9926414958725 else if m = 5 then 257237837745119 else if m = 6 then 257237837745119 else 52613068656119)
def low (j : Axis) : ℤ :=
  (if j = 0 then 25191833731165 else if j = 1 then 25191833731160 else -2667)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 19619122483194 else if t = 1 then -981702347384 else if t = 2 then -48696994390484 else 612898132855) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3306365477664 else if t = 2 then -5277710445146 else -2083333333334) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 39511753217004 else 10832938381975) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999999988))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 11854692780637 else if e = 1 then 838585641440 else if e = 2 then 838585641440 else 838585641440) else 838585641440) else if i = 1 then (if a = 0 then (if e = 0 then 18383236680596 else if e = 1 then 38900391329908 else if e = 2 then 68383236680596 else 68383236680596) else (if e = 0 then -31616763319404 else if e = 1 then -4169046412310 else if e = 2 then 68383236680596 else 68383236680596)) else if i = 2 then (if a = 0 then (if e = 0 then 13017302153000 else if e = 1 then 46266488334343 else if e = 2 then 79827128006443 else 85954192409006) else (if e = 0 then 35954192409006 else if e = 1 then 79250936489990 else if e = 2 then -14045807590994 else 85954192409006)) else (if a = 0 then 117537689551695 else (if e = 0 then -15795643781638 else if e = 1 then 117537689551695 else if e = 2 then 117537689551695 else 17537689551695)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -96601954673561 else -121601954673560) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -121601954673560) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data2.points
  intervals := ⟨Loss3Data2.negative,Loss3Data2.positive,Loss3Data2.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link2
