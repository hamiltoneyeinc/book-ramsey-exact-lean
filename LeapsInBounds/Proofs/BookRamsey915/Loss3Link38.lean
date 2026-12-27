module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data38

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link38
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_2_0_0_-1, branch 1. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 2, 0, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-4347826086957, 0, 0, 0, 0, 1715828651835, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-299910406625, 66952380479452, -5251947904732, -3292733923155, 278078803371, -869364767608, -55420402, -55420402, -3101796431450, 109487051, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨681661575518, 2498564101787, -9884130486693, 1605206263901, 162535519073, 320437831467, -11609679934, -11609679934, -5888610513268, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 2148223590429, -16278882542000, 1914266438433, 173927250641, 352279862991, -12423375046, -12423375046, -261065077739, 0, 0, 0, 0, 0, 0⟩ else
    ⟨697408233320, -50000000000000, 16666666666667, -15050587647211, 8764644517012, -3333333333333, 55420402, 1851851851852, 2222768681379, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99314922244332, 10713582970151, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99314922244332, 10713582970151, 42774069581, 323422687213, -207830536320, -11194977431, -54066649, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99318703508617, 10713140003690, 42688574676, 323423031705, -207513929698, -11166316715, -55420402, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99611099939076, 10701174204951, -199816073909, 328157955718, -3676852861, -4464433423, -3624816339, 0, 0⟩ else
    ⟨-100000000000000, 10644699703818, -18243962520, 252958043737, 341822958531, 21058003504, -11562289884, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2030894709297, 219148061909, 16656231895, 7059555637, 34080056962, -1064574551, -797931246, 171531253, -183929159⟩, 983389607, -44682752458, 0, 0, 0, 0, 0, 0, 0, -925478381821, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 1542003963⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨3228418, 27685404, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨3017415774, 775547825, 0⟩ else
    ⟨1995483398, 4305204146, 0⟩

def rate : Rate := ⟨raw, Loss3Data38.form, 4402850135501, -10713582970151, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -16660062786449 else if j = 1 then -16664636242505 else -16666666666667)
def red (j : Axis) : ℤ :=
  (if j = 0 then -4573456056 else if j = 1 then 0 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -33333333333333 else -33333333333333) else if j = 1 then (if k = 0 then -24998728484053 else if k = 1 then 0 else -33333333333333) else (if k = 0 then -24996698059891 else if k = 1 then -24996698059891 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 4030065795688 else if t = 1 then -1056006765561 else if t = 2 then -7692307692308 else -26222071328255) else if i = 1 then (if t = 0 then 0 else if t = 1 then 5027369477055 else if t = 2 then 9090909090909 else 8397735142954) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -379461785066 else 1861639862620) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 62042088697 else if t = 1 then -231914269639 else if t = 2 then -473631402186 else 1126425501248) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -694461649150) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2749376969292) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7031135621896 else if i = 1 then -1441228810569 else if i = 2 then -7142857142857 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 4036814081819) else (if t = 2 then 0 else -1626490066297))

def dual : Dual := ⟨rate, mass, red, seen, -8333333333333, pack, adj, cn, eq, mix, 0, 63450755, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 39282618001420 else if m = 1 then -218171112492900 else if m = 2 then -218171112492900 else if m = 3 then -71360601576618 else if m = 4 then -216053570114043 else if m = 5 then -69499059535056 else if m = 6 then -69499059535056 else -83212143141234)
def low (j : Axis) : ℤ :=
  (if j = 0 then -164339835771572 else if j = 1 then -164347464867254 else -168213411965344)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -1613094306122 else if t = 1 then -416771798361 else if t = 2 then -706106378919 else -24938503427229) else if i = 1 then (if t = 0 then 0 else if t = 1 then 9977459070536 else if t = 2 then 12836583407501 else 13553907902364) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 12822886186500 else 32469037949014) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 96033628423094))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -12010800562845 else if e = 1 then -45344133896178 else if e = 2 then -45344133896178 else -45344133896178) else -45344133896178) else if i = 1 then (if a = 0 then (if e = 0 then 12797993715165 else if e = 1 then 37261897065467 else if e = 2 then -6057037497521 else -6057037497521) else (if e = 0 then 54643431941473 else if e = 1 then 87443970565217 else if e = 2 then -6057037497521 else -6057037497521)) else if i = 2 then (if a = 0 then (if e = 0 then 11275136666244 else if e = 1 then 40647069440404 else if e = 2 then 70417942541904 else 42879799474485) else (if e = 0 then -7120200525515 else if e = 1 then 30790124413785 else if e = 2 then -57120200525515 else 42879799474485)) else (if a = 0 then 123174234151609 else (if e = 0 then -10159099181724 else if e = 1 then 4366050802777 else if e = 2 then 123174234151609 else 23174234151609)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -75833657265872 else -111478563299188) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -111478563299188) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data38.points
  intervals := ⟨Loss3Data38.negative,Loss3Data38.positive,Loss3Data38.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link38
