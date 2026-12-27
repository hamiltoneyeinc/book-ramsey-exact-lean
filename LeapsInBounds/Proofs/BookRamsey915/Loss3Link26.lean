module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data26

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link26
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_3_1_1_0_-1, branch 7. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨3, 3, 1, 1, 0⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨-1451379262480, 0, 0, 0, 0, 648912304976, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2614368741976, 94377237748411, -4773683997030, -5666160187010, 170554204, -1416728505316, -17055420, 0, -1164906300929, 11534335, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 263586742597, -9610242984273, -871819027705, 358163828, -218306090922, -25583131, -25583131, -5610232853218, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 25543965918224, -16184186903596, 150212582827, 23753396857, 36979242308, 8527710, 8527710, -536819215425, 830315992, 0, 0, 0, 0, 0⟩ else
    ⟨1248259219664, -50000000000000, 16666666666667, -14558789900573, -4847598473267, -3333333333333, 17055420, 1851851851852, -4359373191666, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-99460410207514, -10736651396749, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-99460410207514, -10736651396749, -857257852904, -451896706703, 84933967611, -27406597882, -2310953093, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-99461890650872, -10736491688679, -856112817474, -452050205486, 85309412713, -27480562204, -2307946469, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-99476057021585, -10736633629190, -860545414138, -452554354663, 95180505669, -27602145278, -2432071041, 0, 0⟩ else
    ⟨-99480321070449, -10738255033557, -867652127543, -452907525062, 105317178887, -27468095752, -2589304223, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-2040816326531, -217749500633, 286925837, -10442681959, 31102189686, -318166833, -663245195, -7692186, -179545745⟩, -44886436, -44682752458, 0, 0, 0, 0, 0, 0, 0, 903486415839, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 4182866608⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨2966108, 0, 9981754⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨238516356, 0, 1110472⟩ else
    ⟨107408326, 100227300, 0⟩

def rate : Rate := ⟨raw, Loss3Data26.form, 5741161938814, 10736651396749, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -10716939393265 else if j = 1 then -10745546751126 else -10745546751126)
def red (j : Axis) : ℤ :=
  (if j = 0 then -28607357860 else if j = 1 then 0 else 0)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -28387769300023 else -28387769300023) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -45040132287760) else (if k = 0 then -33333333333333 else if k = 1 then -50000000000000 else 0))
def pack (_i : ℤ) (_e : ℤ) : ℕ :=
  0
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1764205817773 else if t = 1 then -2673347803358 else if t = 2 then -6496262216841 else -19252616893335) else if i = 1 then (if t = 0 then 0 else if t = 1 then 4302545279286 else if t = 2 then 9090909090909 else 12434181175058) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 356997857028 else 6937786466760) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -50000000000000))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -62565311059 else if t = 1 then -217058179208 else if t = 2 then -318296609488 else 1713844481830) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -769230769231 else -508703359719) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -591715976331 else -2671496300208) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -3846153846154))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -7317035245958 else if i = 1 then 2500000000000 else if i = 2 then -6303898329386 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 2 then 0 else 4166666666667) else if i = 1 then (if t = 2 then 0 else -686945550922) else if i = 2 then (if t = 2 then 0 else 3758398056786) else (if t = 2 then 0 else -1326123771242))

def dual : Dual := ⟨rate, mass, red, seen, 4959867712240, pack, adj, cn, eq, mix, 0, 272830044, 1153973234, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then 86372841595325 else if m = 1 then -184849647130334 else if m = 2 then -183723538232178 else if m = 3 then -77005207096019 else if m = 4 then -183723538232178 else if m = 5 then -77005207096019 else if m = 6 then -75792309311833 else -18981717081912)
def low (j : Axis) : ℤ :=
  (if j = 0 then -129832034837033 else if j = 1 then -124630734374009 else -124630734374009)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 1626698087534 else if t = 1 then 1523931719754 else if t = 2 then 1542206703444 else -26173452093642) else if i = 1 then (if t = 0 then 0 else if t = 1 then 12166914021340 else if t = 2 then 16103526203115 else 15050579136759) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 17131064112494 else 35935463132366) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 99857575032800))
def lh (i : ℤ) (_j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if a = 0 then (if e = 0 then -4542386134832 else if e = 1 then -37875719468165 else if e = 2 then -37875719468165 else -37875719468165) else -37875719468165) else if i = 1 then (if a = 0 then (if e = 0 then 16583766204112 else if e = 1 then 44923348354356 else if e = 2 then 5050117623347 else 5050117623347) else (if e = 0 then 81656099506414 else if e = 1 then 105050117623347 else if e = 2 then 5050117623347 else 5050117623347)) else if i = 2 then (if a = 0 then (if e = 0 then 14861612413647 else if e = 1 then 65420670093950 else if e = 2 then 116008335132112 else 40998264301615) else (if e = 0 then -9001735698385 else if e = 1 then 36626061627538 else if e = 2 then -59001735698385 else 40998264301615)) else (if a = 0 then 144765410328436 else (if e = 0 then 11432076995103 else if e = 1 then 48379889104631 else if e = 2 then 144765410328436 else 44765410328436)))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -123613986095848 else -123613986095848) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -163899269140456) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data26.points
  intervals := ⟨Loss3Data26.negative,Loss3Data26.positive,Loss3Data26.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link26
