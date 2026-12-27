module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link3
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 2_3_1_1_0_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 2, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, -69948789951, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨3036730477586, 75402076573680, -4295028883332, -5659084312366, 644480820394, -1414211272221, -5458496115, 0, -2529403574947, 4830038127, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, -8780887284786, -7621238046954, -1611059119458, 688422857253, -401645168123, 0, 0, -6250000000000, 2071205607, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 11314949827360, -12344787677283, -6299629166247, 710098855440, -1575298729552, 2070855603, 2070855603, 266043920875, 0, 0, 0, 0, 0, 0⟩ else
    ⟨-1184723488715, -50000000000000, 11366516091407, -14593663130426, -510624463035, -3333333333333, 579272612864, 1851851851852, -3721140852593, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99903284072700, -10526044212281, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99903284072700, -10526044212281, -120963069319, -344074394657, 41773889442, -27292480574, -2100790070, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99906561363167, -10526315789474, -119483621459, -344211428627, 40591861759, -27259736063, -2071205607, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99911690377979, -10525374754990, -115951929374, -344695149707, 41489698300, -27408669927, -2070855603, 0, 0⟩ else
    ⟨-99913355940728, -10525597575346, -115190935939, -344708875771, 39968689013, -27358024609, -2046328135, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -214572417109, 3640952413, -7123798001, 19319172993, -648938258, -406584335, 22849219, -122975899⟩, -30743975, -44682752458, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 749735871⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 21189463, 4215889⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 11662038, 53503119⟩ else
    ⟨0, 25080844, 52995652⟩

def rate : Rate := ⟨raw, Loss3Data3.form, 1899898871167, 10526044212281, prices, 0, 0⟩

def mass (_j : Axis) : ℤ :=
  -20000000000000
def red (_j : Axis) : ℤ :=
  0
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -30821585144898 else -30821585144898) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -47488251811565) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -5878773530655 else if t = 1 then -7692307692308 else if t = 2 then -8676084980456 else -5556178297054) else if i = 1 then (if t = 0 then 0 else if t = 1 then 3870114611296 else if t = 2 then 10000000000000 else 20973196693246) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 3865335258027 else 14115140787416) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 306189488740 else if t = 1 then 117509257514 else if t = 2 then 108004625230 else -460017679489) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -892857142857 else -1015547930104) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -1000000000000 else -2008292473487) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3113358216999))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7338169695255 else if i = 1 then -1443516593148 else if i = 2 then -8751875950089 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else 1250000000000) else if i = 2 then (if t = 2 then 0 else 4977420761012) else (if t = 2 then 0 else -2717778831749))

def dual : Dual := ⟨rate, mass, red, seen, 2511748188435, pack, adj, cn, eq, mix, 60099274777, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -30061570688635 else if m = 1 then -228442434858440 else if m = 2 then -227385951451588 else if m = 3 then -88703972398379 else if m = 4 then -227385951451588 else if m = 5 then -88703972398379 else if m = 6 then -87501006826444 else -103556565104892)
def low (j : Axis) : ℤ :=
  (if j = 0 then -132814148846894 else if j = 1 then -124602062860036 else -124602062860036)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -7960926707236 else if t = 1 then -1387722767779 else if t = 2 then -1124264968186 else 6399922573066) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12156845088888 else if t = 2 then 18067278282273 else 24846271606196) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 29213161344984 else 34852001771925) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 100000000000014))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then 489641529657 else if e = 1 then -32843691803676 else if e = 2 then -32843691803676 else -32843691803676) else -32843691803676) else if i = 1 then (if a = 0 then (if e = 0 then 16566145572213 else if e = 1 then 46799648867177 else if e = 2 then -9480811619839 else -9480811619839) else (if e = 0 then 62977731097963 else if e = 1 then 90519188380161 else if e = 2 then -9480811619839 else -9480811619839)) else if i = 2 then (if a = 0 then (if e = 0 then 16177590760357 else if e = 1 then 65663863267500 else if e = 2 then 115150135774642 else 32904287956335) else (if e = 0 then -17095712043665 else if e = 1 then 30059110099373 else if e = 2 then -67095712043665 else 32904287956335)) else (if a = 0 then 116833700856929 else (if e = 0 then -16499632476404 else if e = 1 then 116833700856929 else if e = 2 then 116833700856929 else 16833700856929)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -117485750681928 else -117485750681928) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -159290762246776) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data3.points
  intervals := ⟨Loss3Data3.negative,Loss3Data3.positive,Loss3Data3.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link3
