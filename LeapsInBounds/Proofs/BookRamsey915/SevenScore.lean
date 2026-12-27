module
public import LeapsInBounds.Proofs.BookRamsey915.GraphTotal
public import LeapsInBounds.Proofs.BookRamsey915.SevenForm

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
open Columns Border Bernstein Seven

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

lemma scale_score (m : ℤ) (p : Moments) (i : I) :
    score G (scaleMoments m p) i = m*score G p i := by
  simp only [scaleMoments,score]
  ring

noncomputable def signature : ℤ := ∑ j, Top.sign G j

lemma signSum : (∑ i, ∑ j, Top.mass G i j * (Top.sign G j:ℝ)) = signature G := by
  rw [sum_comm]
  simp only [← sum_mul,Top.colMass,one_mul,signature,Int.cast_sum]

lemma interval7 (t : G.T 23 = -7) (j : I) :
    (Seven.left (doubles G):ℝ) ≤ 4*|(Top.joint G).t j| ∧
    4*|(Top.joint G).t j| ≤ 41 := by
  have a := Top.leftBound G j
  have b := Top.rightBound G j
  have e : (Seven.left (doubles G):ℝ) = 4*Top.left G := by
    unfold doubles Seven.left Top.left
    norm_num [t]
  rw [e]
  rw [t] at b
  norm_num at b
  have s := sq_abs ((Top.joint G).t j)
  have x := abs_nonneg ((Top.joint G).t j)
  constructor <;> nlinarith only [a,b,s,x]

def poly7 (f : Seven.Form) : I → Moments
  | none => f.raw.border
  | some i => f.raw.localPoly (kind G i)

lemma pay7 (f : Seven.Form) (i : I) :
    payment G f.graph i = 49*den6*score G (poly7 G f i) i := by
  cases i <;> simp only [payment,Seven.Form.graph,poly7,scale_score,mul_assoc]

lemma spectral7 (t : G.T 23 = -7) {f : Seven.Form} (a : Checked (doubles G) f) :
    (∑ i, payment G f.graph i) + 49*den6*f.mult*signature G ≤ 49*50*f.node := by
  have valid := a.weights
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq] at valid
  have mem (i : I) : poly7 G f i ∈ f.polys := by
    cases i with
    | none => exact valid.1.2.2
    | some i =>
      have h := legal G i
      rw [t,neg_neg] at h
      exact (of_decide_eq_true (each_ok valid.2 _ h)).1
  have eachMass (i j : I) :
      Top.mass G i j*((den6:ℝ)*(value (poly7 G f i) ((Top.joint G).t j)
        ((Top.joint G).k j)+f.mult*Top.sign G j)) ≤ Top.mass G i j*f.node := by
    have r := interval7 G t j
    have p := pointwise a (mem i) ((Top.joint G).value j) r.1 r.2
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa [Top.sign] using p
  have u := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => eachMass i j
  have expand (i j : I) (y : ℝ) :
      Top.mass G i j*((den6:ℝ)*(y+f.mult*Top.sign G j)) =
        den6*(Top.mass G i j*y)+(den6:ℝ)*f.mult*(Top.mass G i j*Top.sign G j) := by ring
  simp only [expand,sum_add_distrib,← mul_sum,score_eq,signSum,← sum_mul,Top.rowMass,
    sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul] at u
  have z : den6 * (∑ i, score G (poly7 G f i) i) + den6*f.mult*signature G ≤ 50*f.node := by
    norm_num at u
    exact_mod_cast u
  simp only [pay7,← mul_sum]
  linarith only [z]

theorem seven_bound (t : G.T 23 = -7) {f : Seven.Form} (a : Checked (doubles G) f) :
    0 ≤ upperCost G f.maxima + offset f (signature G) := by
  have v := a.weights
  rw [eligible,Bool.and_eq_true,decide_eq_true_eq] at v
  have e : -G.T 23 = 7 := by omega
  have u := graph_upper G (w := f.graph) (c := f.maxima) (by rw [e]; exact a.graph)
  have l := graph_lower G f.graph (by omega) (.inr t) (.inl v.1.2.1) (by
    rw [e]
    intro i hi
    have h := (of_decide_eq_true (each_ok v.2 i hi)).2
    simp [Seven.Form.graph,scaleMoments,h.1,h.2])
  rw [show f.graph.rmax = 0 from v.1.1] at l
  unfold offset
  linarith only [l,u,spectral7 G t a]

lemma universal7 (t : G.T 23 = -7) {f : Seven.Form} (a : Checked (doubles G) f)
    {s v e : ℤ} (h : universal (doubles G) s f v e = true)
    (dir : f.mult*s ≤ f.mult*signature G) : False := by
  rw [universal,Bool.and_eq_true,decide_eq_true_eq] at h
  have mem (i) := legal G i
  simp only [t,neg_neg] at mem
  have vc (i : V) : f.maxima.vtx (kind G i) ≤ v := by
    have r := each_ok h.1 _ (mem i)
    rw [Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1
  have ec (i j : V) (ord : before (kind G i) (kind G j)) :
      f.maxima.pair (kind G i) (kind G j) ≤ e := by
    have r := each_ok h.1 _ (mem i)
    rw [Bool.and_eq_true] at r
    exact of_decide_eq_true (each_ok r.2 _ (mem j)) ord
  have b (i : V) (_ : i ∈ univ) :
      2*f.maxima.vtx (kind G i) + (∑ j ∈ J i, pairCap f.maxima (kind G i) (kind G j)) ≤
      2*v+48*e := by
    have d := sum_le_sum (s := J i) (g := fun _ => e)
      (f := fun j => pairCap f.maxima (kind G i) (kind G j)) fun j _ => by
        unfold pairCap
        split
        next a => exact ec i j a
        next a => exact ec j i (by unfold before at *; omega)
    rw [sum_const,nsmul_eq_mul,show ((J i).card:ℤ)=48 by simp [card_erase_of_mem]] at d
    linarith only [d,vc i]
  have z := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,show ((univ : Finset V).card:ℤ) = 49 by simp] at z
  have r := seven_bound G t a
  unfold upperCost at r
  have y := h.2
  norm_num [offset,den6] at r y z
  linarith only [r,y,z,dir]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert
