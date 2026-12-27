module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data10

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link10
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 1. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨3593066221672, 0, 0, 0, 0, 374906181154, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2701745247676, 30528530566663, -20535232246761, -5957809066085, 16002523650616, -1486125136680, -1272588407, 0, -2783760946994, 393148931, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -18035784231328, -25000000000000, -3601529529139, 15950601384392, -887906415830, -5821706771, -5821706771, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, -6470703915176, -5707734962433, -4714027829640, -1424038632705, -5813693215, 7086281622, -4166666666667, 0, 0, 0, 0, 0, 0⟩ else
    ⟨2574067355743, -50000000000000, 16666666666667, -50000000000000, 16666666666667, -2351634161559, 1272588407, 1313172711700, -2989519636764, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99548917620518, 10736125051610, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99548917620518, 10736125051610, 51437314986, 326981154399, -187532247955, -6362942034, 243145273, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99569397427784, 10738255033557, 29884073049, 328924107282, -174839018581, -5821706771, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-100000000000000, 10702398429630, -324617539260, 327272457384, 180741145320, 7690426799, -6449987419, 0, 0⟩ else
    ⟨-99963428611097, 10732929273507, 269098329271, 243529327403, 351477333074, 23820654855, -12596298231, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2031850095958, 219134302319, 7395765153, 7365936728, 12487471654, -843990934, -344226986, 135801218, -47460339⟩, -11865085, -44682752458, 0, 0, 0, 0, 0, 0, 0, -16666666666667, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 90985127⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 12817162, 145941034⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 2802338253, 694424379⟩ else
    ⟨0, 1706499812, 1506763681⟩

def rate : Rate := ⟨raw, Loss3Data10.form, 3591361513653, -10736125051610, prices, 74726686, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  -25000000000000
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -46954906367447 else -46954906367447) else if j = 1 then (if k = 0 then -50000000000000 else if k = 1 then 0 else -46954906367447) else (if k = 0 then -50000000000000 else if k = 1 then -50000000000000 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then 0 else (if e = 1 then 0 else if e = 2 then 28250661620216 else 0))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -8118006439973 else if t = 1 then -8333333333333 else if t = 2 then -8240921435589 else -21900514402002) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4627796850289 else if t = 2 then 12500000000000 else 21925438076571) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 6181073807741 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 904988043660 else if t = 1 then 107779427873 else if t = 2 then -539844064455 else 1892149583904) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1083401622748) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 1060609312210))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then -973319325592 else if i = 2 then -7763336134716 else 2754794999230)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 4938099876707) else (if t = 2 then 0 else -2715904815895))

def dual : Dual := ⟨rate, mass, red, seen, 3045093632553, pack, adj, cn, eq, mix, 100770385849, 0, 0, 8178081685418, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -307873029803127 else if m = 1 then -299119684328421 else if m = 2 then -299119684328421 else if m = 3 then -129711873561701 else if m = 4 then -299119684328421 else if m = 5 then -129711873561701 else if m = 6 then -129711873561701 else -308047918221387)
def low (_j : Axis) : ℤ :=
  -45255537006728
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -23529689135160 else if t = 1 then -2150944924657 else if t = 2 then 5518348113299 else -26847381677676) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13146716613194 else if t = 2 then 18464115031276 else 25900649080562) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 25158806882196 else 76075192925156) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99999999998160))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -2624343268078 else if e = 1 then -35957676601411 else if e = 2 then -7707014981195 else -35957676601411) else -35957676601411) else if i = 1 then (if a = 0 then (if e = 0 then 15153984295986 else if e = 1 then 39715455403272 else if e = 2 then -4789233156279 else -33039894776495) else (if e = 0 then 20746038906319 else if e = 1 then 66960105223505 else if e = 2 then -33039894776495 else -33039894776495)) else if i = 2 then (if a = 0 then (if e = 0 then 15823422328749 else if e = 1 then 54216897396453 else if e = 2 then 120861034084373 else 23429375479110) else (if e = 0 then -26570624520890 else if e = 1 then 34080068071807 else if e = 2 then -76570624520890 else 23429375479110)) else (if a = 0 then (if e = 0 then 63984027259277 else if e = 1 then 63984027259277 else if e = 2 then 92234688879493 else -36015972740723) else (if e = 0 then -61547037334418 else if e = 1 then 63984027259277 else if e = 2 then -36015972740723 else -36015972740723)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -142554644720560 else -142554644720560) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -142554644720560) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data10.points
  intervals := ⟨Loss3Data10.negative,Loss3Data10.positive,Loss3Data10.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link10
