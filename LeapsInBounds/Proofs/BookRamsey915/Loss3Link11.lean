module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data11

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link11
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_1_2, branch 2. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 29945784513, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨3547736757874, 40215795792177, -8018302022862, -5643523412658, 166505063427, -1610802778947, -9689980045, 0, -3322440087146, 4679828219, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -8354730256637, -15625142108620, -1858320334710, 141376432189, -854325618658, -10098316585, -10098316585, -6250000000000, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, -33333333333333, -9984413386420, -9653481794346, 50616287715, -3030303030303, -7476824323, 17166804368, -4166666666667, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, -50000000000000, 16666666666667, -50000000000000, 5055147953482, -1202756929064, 9689980045, 1851851851852, 331751660823, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99537085836757, -7371332152761, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99537085836757, -7371332152761, -2073480932109, -529799794402, 45321430392, -48449900223, -4103949857, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99562532419400, -7371397408007, -2079398219578, -528967141529, 59509547721, -48304202398, -4269111660, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99842140347844, -7407794923404, -2290636219092, -544410494058, 369850592748, -35035212944, -10187258515, 0, 0⟩ else
    ⟨-100000000000000, -7408017557372, -2053250840298, -585277395886, 426595435179, -26423530096, -12123835214, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2032435418235, -150303093371, -36635939280, -10457199235, 13709030922, -1455959024, -359613402, 94259047, -34798617⟩, 4118469171, -44682752458, 0, 0, 0, 0, 0, 0, 0, 815574685020, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 405036099⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 100669392, 96590939⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 2321843409, 42920243⟩ else
    ⟨0, 2940659837, 647822049⟩

def rate : Rate := ⟨raw, Loss3Data11.form, 17441197273273, 7371332152761, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -25000000000000
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -50000000000000 else -50000000000000) else if j = 1 then (if k = 0 then -45424906233745 else if k = 1 then 0 else -50000000000000) else (if k = 0 then -45424906233745 else if k = 1 then -45424906233745 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -7610253420417 else if t = 1 then -8333333333333 else if t = 2 then -7056691434750 else -19608361231358) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4280515909162 else if t = 2 then 12500000000000 else 29425800294543) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 5878214551852 else 50000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 652485466692 else if t = 1 then 63597470090 else if t = 2 then -375705403053 else 2110671928658) else if i = 1 then (if t = 0 then 0 else if t = 1 then -277008310249 else if t = 2 then -826446280992 else -1160370090664) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -694444444444 else -5000000000000) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 3881124389352))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -8333333333333 else if i = 1 then 106430546005 else if i = 2 then -6373757094291 else -7255475433711)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else -4166666666667) else if i = 1 then (if t = 2 then 0 else 1470588235294) else if i = 2 then (if t = 2 then 0 else 4407838128193) else (if t = 2 then 0 else 2158100419782))

def dual : Dual := ⟨rate, mass, red, seen, -4575093766255, pack, adj, cn, eq, mix, 38759920178, 7278845192, 2134555830, 7762680255777, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -257225352349865 else if m = 1 then -284489731977414 else if m = 2 then -284489731977414 else if m = 3 then -108653012395833 else if m = 4 then -284489731977414 else if m = 5 then -108653012395833 else if m = 6 then -108653012395833 else -259224151416139)
def low (_j : Axis) : ℤ :=
  -144244257270972
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -16964622133992 else if t = 1 then -886658680196 else if t = 2 then 4764387101640 else -27618409779630) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13645427182332 else if t = 2 then 18895664006005 else 30908808427910) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 24890160505118 else 82345740348686) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -48179955524232))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -209620491591 else if e = 1 then -33542953824924 else if e = 2 then -33542953824924 else -33542953824924) else -33542953824924) else if i = 1 then (if a = 0 then (if e = 0 then 13681133311010 else if e = 1 then 46431221527941 else if e = 2 then -28163243992352 else -28163243992352) else (if e = 0 then 34627853784996 else if e = 1 then 71836756007648 else if e = 2 then -28163243992352 else -28163243992352)) else if i = 2 then (if a = 0 then (if e = 0 then 10868826887695 else if e = 1 then 51482790498370 else if e = 2 then 92988960957575 else 30448995868268) else (if e = 0 then -10178503522582 else if e = 1 then 35631167800683 else if e = 2 then -69551004131732 else 30448995868268)) else (if a = 0 then (if e = 0 then 80258616195001 else if e = 1 then 80258616195001 else if e = 2 then 80258616195001 else -19741383804999) else (if e = 0 then -53074717138332 else if e = 1 then 80258616195001 else if e = 2 then -19741383804999 else -19741383804999)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -117974343635330 else -117974343635330) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -117974343635330) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (2)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data11.points
  intervals := ⟨Loss3Data11.negative,Loss3Data11.positive,Loss3Data11.intervals⟩

theorem normalOK : caps.normalsOK shape (2) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (2) lines = true := by decide +kernel

theorem graph : caps.Checked shape (2) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link11
