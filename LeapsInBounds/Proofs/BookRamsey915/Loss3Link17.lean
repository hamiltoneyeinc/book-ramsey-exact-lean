module
public import LeapsInBounds.Proofs.BookRamsey915.Block
public import LeapsInBounds.Proofs.BookRamsey915.Loss3Data17

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss3Link17
open Columns Bernstein BookGraph.Cert.Triples

set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

-- Low shape 3_2_0_1_1_-1, branch 0. Vertex and cross charges are transferred
-- to their matching low and star columns before checking the graph.
def shape : Shape := ⟨2, 3, 0, 1, 1⟩

def rows (i : Kind) : Row :=
  if i.x = 0 ∧ i.r = 0 then ⟨4347826086957, 0, 0, 0, 0, 37055594741, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨2889400035367, 29529369054779, -5744138385048, -7340302909007, 54126411029, -1792182089638, -5412641103, 0, -2221070155623, 4721382974, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨4347826086957, 16062587582950, -11337707572609, -127457501641, 416491755076, 38525734686, -27130204607, -27130204607, -882915181585, 2023869669, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨4347826086957, 26809675510291, -16666666666667, 983417930903, 390952620762, 405079789234, -30544393667, -30544393667, -590781823961, 1078695193, 0, 0, 0, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-3628036134462, -50000000000000, 25000000000000, -50000000000000, 25000000000000, 2140951053934, 21077573271, 1254965377383, -3082557195377, 0, 0, 0, 0, 0, 0⟩ else
    ⟨4545454545455, 50000000000000, -16666666666667, -49602455538646, -3087246084166, -2973320886602, 11692167045, 1851851851852, -3873678660519, 0, 0, 0, 0, 0, 0⟩

def poly (i : Kind) : Moments :=
  if i.x = 0 ∧ i.r = 0 then ⟨-55584174905360, -10526238174616, 0, 0, 0, 0, 0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨-55584800675147, -10526315789474, -119611308720, -343648056970, 36507499240, -27063205515, -2015062423, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨-55584426244869, -10526269348509, -118440609796, -343896900575, 37507129747, -27130204607, -2023869669, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨-55589229400421, -10525611260500, -114327551218, -344431266680, 38213028441, -27266546159, -2020448202, 0, 0⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨-55602381622091, -10524187276135, -108448813345, -344879381709, 38735406540, -27430997200, -2017543779, 0, 0⟩ else
    ⟨-55592694275636, -10525181508536, -112501478151, -344624211923, 38332919434, -27315791468, -2017703298, 0, 0⟩

def raw : Weights := ⟨rows, poly, ⟨-1136342050626, -214576705477, 3338062316, -7151995666, 17188389480, -609362468, -366546439, 14949709, -106502380⟩, -894531100, -15141789252, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def prices (i : Kind) : Price :=
  if i.x = -1 ∧ i.r = 0 then ⟨0, 0, 748725390⟩ else
    if i.x = 0 ∧ i.r = 0 then ⟨0, 0, 0⟩ else
    if i.x = 0 ∧ i.r = 1 then ⟨0, 4850929, 0⟩ else
    if i.x = 0 ∧ i.r = 2 then ⟨0, 1948368, 0⟩ else
    if i.x = 0 ∧ i.r = 3 then ⟨0, 0, 39182132⟩ else
    if i.x = 1 ∧ i.r = 2 then ⟨25713042, 0, 128181155⟩ else
    ⟨0, 0, 66041630⟩

def rate : Rate := ⟨raw, Loss3Data17.form, 1889324638137, 10526238174616, prices, 0, 0⟩

def mass (j : Axis) : ℤ :=
  (if j = 0 then -33333333333333 else if j = 1 then -33333333333333 else -25000000000000)
def red (j : Axis) : ℤ :=
  (if j = 0 then -28992733579240 else if j = 1 then -28992733579240 else -664878371567)
def seen (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -29619854200574 else -29368589569863) else if j = 1 then (if k = 0 then -33333333333333 else if k = 1 then 0 else -29368589569862) else (if k = 0 then -33333333333333 else if k = 1 then -33333333333333 else 0))
def pack (i : ℤ) (e : ℤ) : ℕ :=
  (if i = 2 then (if e = 1 then 0 else if e = 2 then 0 else 100000000000000) else (if e = 1 then 0 else if e = 2 then 0 else 2659513486268))
def adj (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -2916852103180 else if t = 1 then -6666666666667 else if t = 2 then -10331628419543 else -11688797112305) else if i = 1 then (if t = 0 then 0 else if t = 1 then 5529328323185 else if t = 2 then 11111111111111 else 18414365193524) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 50911686366 else 1425718195509) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 516758204071))
def cn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then -286194796755 else if t = 1 then -143756366924 else if t = 2 then 267906297540 else 509695560299) else if i = 1 then (if t = 0 then 0 else if t = 1 then -250000000000 else if t = 2 then -854700854701 else -1177580594359) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then -984797057534 else -2857142857143) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else -2164240468983))
def eq (i : ℤ) : ℤ :=
  (if i = 0 then -10000000000000 else if i = 1 then 1383873120397 else if i = 2 then 4606569094365 else 5555555555556)
def mix (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then -5555555555556 else if i = 1 then (if t = 2 then 980392156863 else 374120595206) else if i = 2 then (if t = 2 then -346937534970 else -957244503222) else (if t = 2 then -641928120083 else -1223511232827))

def dual : Dual := ⟨rate, mass, red, seen, 3713479132759, pack, adj, cn, eq, mix, 0, 0, 0, 0, 0, 0, 0, 0⟩

def normal (m : ℤ) : ℤ :=
  (if m = 0 then -295510913472086 else if m = 1 then -327269978120611 else if m = 2 then -327269978120612 else if m = 3 then -93907324067370 else if m = 4 then -328425319381379 else if m = 5 then -117186720006188 else if m = 6 then -117186720006188 else -6642348921323)
def low (j : Axis) : ℤ :=
  (if j = 0 then -242472388743074 else if j = 1 then -242472388743076 else -133181416016883)
def nn (i : ℤ) (t : ℤ) : ℤ :=
  (if i = 0 then (if t = 0 then 7441064715634 else if t = 1 then 1794721580531 else if t = 2 then -3631004246984 else -6848375852333) else if i = 1 then (if t = 0 then 0 else if t = 1 then 13668728358556 else if t = 2 then 18202788000295 else 25255247698066) else if i = 2 then (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 25296517618396 else 35306451625955) else (if t = 0 then 0 else if t = 1 then 0 else if t = 2 then 0 else 51477100939398))
def lh (i : ℤ) (j : Axis) (a : ℤ) (e : ℤ) : ℤ :=
  (if i = 0 then (if j = 0 then (if a = 0 then (if e = 0 then -185277973705 else if e = 1 then -50185277973705 else if e = 2 then -50185277973705 else 49814722026295) else -50185277973705) else if j = 1 then (if a = 0 then (if e = 0 then -185277973705 else if e = 1 then -50185277973705 else if e = 2 then -50185277973705 else 49814722026295) else -50185277973705) else (if a = 0 then (if e = 0 then -259389163187 else if e = 1 then -99999999999997 else if e = 2 then -99999999999997 else -97340486513729) else -99999999999997)) else if i = 1 then (if j = 0 then (if a = 0 then (if e = 0 then 4679008340324 else if e = 1 then 35751680518984 else if e = 2 then -23458617891327 else 76541382108673) else (if e = 0 then 24168874129857 else if e = 1 then -123458617891327 else if e = 2 then -23458617891327 else -23458617891327)) else if j = 1 then (if a = 0 then (if e = 0 then 4679008340324 else if e = 1 then 35751680518984 else if e = 2 then -23458617891327 else 76541382108673) else (if e = 0 then 24168874129857 else if e = 1 then -123458617891327 else if e = 2 then -23458617891327 else -23458617891327)) else (if a = 0 then (if e = 0 then 18491916400673 else if e = 1 then 15567385941353 else if e = 2 then -81508083599327 else -78848570113059) else (if e = 0 then 18491916400673 else if e = 1 then 11235999401712 else if e = 2 then -81508083599327 else -81508083599327))) else if i = 2 then (if j = 0 then (if a = 0 then (if e = 0 then -8740292538930 else if e = 1 then 24728376443867 else if e = 2 then 58288247265183 else 175538810424618) else (if e = 0 then 25538810424618 else if e = 1 then 84377935692415 else if e = 2 then -24461189575382 else 75538810424618)) else if j = 1 then (if a = 0 then (if e = 0 then -8740292538930 else if e = 1 then 24728376443867 else if e = 2 then 58288247265183 else 175538810424618) else (if e = 0 then 25538810424618 else if e = 1 then 84377935692415 else if e = 2 then -24461189575382 else 75538810424618)) else (if a = 0 then (if e = 0 then 11655886656374 else if e = 1 then 12533238441627 else if e = 2 then 13402087775199 else -83938398738533) else (if e = 0 then 13402087775199 else if e = 1 then 11101309586056 else if e = 2 then -186597912224801 else -86597912224801))) else (if j = 0 then (if a = 0 then (if e = 0 then 151829114041499 else if e = 1 then 151829114041499 else if e = 2 then 151829114041499 else 251829114041499) else (if e = 0 then 42400570732584 else if e = 1 then 101829114041499 else if e = 2 then -48170885958501 else -48170885958501)) else if j = 1 then (if a = 0 then (if e = 0 then 151829114041499 else if e = 1 then 151829114041499 else if e = 2 then 151829114041499 else 251829114041499) else (if e = 0 then 42400570732584 else if e = 1 then 101829114041499 else if e = 2 then -48170885958501 else -48170885958501)) else (if a = 0 then (if e = 0 then 20808587253809 else if e = 1 then 20808587253809 else if e = 2 then 20808587253809 else 23468100740077) else (if e = 0 then 20734102823431 else if e = 1 then 20808587253809 else if e = 2 then 20808587253809 else -179191412746191))))
def hh (j : Axis) (k : Axis) : ℤ :=
  (if j = 0 then (if k = 0 then 0 else if k = 1 then -13934131223108 else -56490139901080) else if j = 1 then (if k = 0 then 0 else if k = 1 then 0 else -56490139901080) else 0)

def caps : Caps := ⟨normal,low,nn,lh,hh⟩
def lines := dual.lines shape (-1)

theorem spectrum : rate.Checked shape.N7 where
  weights := by decide +kernel
  isolated := Loss3Data17.points
  intervals := ⟨Loss3Data17.negative,Loss3Data17.positive,Loss3Data17.intervals⟩

theorem normalOK : caps.normalsOK shape (-1) lines dual.mm1 = true := by decide +kernel
theorem crossOK : caps.crossOK shape lines = true := by decide +kernel
theorem edgesOK : caps.edgesOK shape lines = true := by decide +kernel
theorem lowsOK : caps.lowsOK shape lines = true := by decide +kernel
theorem starsOK : caps.starsOK shape (-1) lines = true := by decide +kernel

theorem graph : caps.Checked shape (-1) dual :=
  ⟨normalOK,crossOK,edgesOK,lowsOK,starsOK⟩

end LeapsInBounds.Proofs.BookRamsey915.Loss3Link17
