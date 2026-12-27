module
public import LeapsInBounds.Proofs.BookRamsey915.MixedLines

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
open Columns Border Bernstein

set_option maxHeartbeats 2400000
local notation "V" => Fin (4 * 9 + 13)
local notation "I" => Option V
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

open Matrix
local notation "D" => BookGraph.borderedDeficit (m := 9)
local notation "T" => BookGraph.borderedAdjacency (m := 9)
local notation "J" => (fun i : V => univ.erase i)

def layers (f : ℤ → Ledger) := f 0+f 1+f 2+f 3

def lastRed (s : Shape) (ru rt rh : ℤ) :=
  points s fun i _ r =>
    if i = unitId then ru*r else if i = peak then rt*r else if i.x = 1 then rh*r else 0

def singleBlue : Ledger where
  nn a b A e _ := if a = 2 ∧ b = 2 ∧ A = 0 ∧ e = 1 then 1 else 0

lemma layersZero {s : Shape} (L : Label G s) (f : ℤ → Ledger)
    (p : ∀ i, 0 ≤ i → i ≤ 3 → Ledger.eval L (f i) = 0) : Ledger.eval L (layers f) = 0 := by
  simp only [layers,Ledger.add,p 0 (by decide) (by decide),p 1 (by decide) (by decide),
    p 2 (by decide) (by decide),p 3 (by decide) (by decide),add_zero]

lemma layerOnly (i j : V) (x : G.low i = 1) : mm G i j = 0 ∧ mm G j i = 0 := by
  simp [mm,kind,mid,x]

lemma singleEval {s : Shape} (L : Label G s) :
    Ledger.eval L singleBlue = ∑ i, ∑ j ∈ J i, mm G i j := by
  rw [L.sumOff]
  simp only [Ledger.eval,singleBlue,sum_const_zero,zero_add,sides,
    fun j v => (layerOnly G _ v (L.low j)).1,fun j v => (layerOnly G _ v (L.low j)).2,
    add_zero]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    simp [mm,mid,Label.tagRad i hi,Label.tagRad j (mem_erase.mp hj).2]

lemma lastEval {s : Shape} {d : ℤ} (L : Branch G s d) (d2 : d = 2) (R : G.redMass = 124)
    (ru rt rh : ℤ) : Ledger.eval L.toLabel (lastRed s ru rt rh) = 60*ru+4*rt+18*rh := by
  obtain ⟨u,t,_,h⟩ := L.specialRed d2 R
  rw [lastRed,L.toLabel.pts,L.toLabel.splitSum]
  have low (j) : (if kind G (L.atLow j) = unitId then ru*G.red (L.atLow j) else
      if kind G (L.atLow j) = peak then rt*G.red (L.atLow j) else
      if (kind G (L.atLow j)).x = 1 then rh*G.red (L.atLow j) else 0) = rh*6 := by
    simp [L.lowKind,h _ (L.low j),unitId,peak]
  have n (i) (hi : i ∈ normals G) :
      (if kind G i = unitId then ru*G.red i else if kind G i = peak then rt*G.red i else
        if (kind G i).x = 1 then rh*G.red i else 0) =
      (if radius G i = 1 then ru*G.red i else 0)+(if radius G i = 3 then rt*G.red i else 0) := by
    rw [Label.tagRad i hi]
    simp only [unitId,peak,Kind.mk.injEq,true_and]
    split_ifs <;> omega
  rw [sum_congr rfl n,sum_congr rfl (fun j _ => low j),sum_add_distrib,layerSum,layerSum,
    ← mul_sum,← mul_sum,u,t,sum_const,nsmul_eq_mul,show (univ : Finset Axis).card = 3 by decide]
  push_cast; ring

structure Dual where
  r : Rate
  m : Axis → ℤ
  red : Axis → ℤ
  seen : Axis → Axis → ℤ
  hhU : ℤ
  pk : ℤ → ℤ → ℕ
  adj : ℤ → ℤ → ℤ
  cn : ℤ → ℤ → ℤ
  eq : ℤ → ℤ
  lhU : ℤ → ℤ → ℤ
  hh : ℕ
  htri : ℕ
  triangle : ℕ
  ub : ℕ
  ru : ℤ
  rt : ℤ
  rh : ℤ
  mm1 : ℤ

namespace Dual
variable (w : Dual)

def identities (s : Shape) :=
  balance s w.m w.red+symmetryLines s w.seen+Ledger.scale w.hhU (hhLine s)+
  layers fun i => Ledger.scale (w.eq i) (normalEq s i) +
    (axes fun j => Ledger.scale (w.lhU i (s.H j)) (mixedLine s i j)) +
    layers fun j => Ledger.scale (w.adj i j) (adjLine s i j)+
      Ledger.scale (w.cn i j) (cnLine s i j)

lemma identitiesZero {s : Shape} (L : Label G s) : Ledger.eval L (w.identities s) = 0 := by
  rw [identities,Ledger.add,Ledger.add,Ledger.add,Ledger.smul,L.balanceEval,L.symEval,L.hhEval,
    mul_zero,add_zero,add_zero,zero_add]
  refine layersZero G L _ fun i lo hi => ?_
  have e := axesZero G L (fun j => Ledger.scale (w.lhU i (s.H j)) (mixedLine s i j)) fun j =>
    by rw [Ledger.smul,L.mixEval i lo hi]; ring
  rw [Ledger.add,Ledger.add,e,Ledger.smul,L.normalEval i lo hi,mul_zero,add_zero,zero_add]
  refine layersZero G L _ fun j a b => ?_
  rw [Ledger.add,Ledger.smul,Ledger.smul,L.adjEval i j a b,L.cnEval i j lo hi a b]; ring

def lines (s : Shape) (d : ℤ) :=
  baseLedger s w.r.w + fourthPart s w.r + w.identities s + packLines s w.pk +
  Ledger.scale w.htri (lowTriangles s) + Ledger.scale w.hh (displacement s) +
  Ledger.scale w.triangle (triPart s (triCost d)) + Ledger.scale w.ub (peakBudget s d) +
  lastRed s w.ru w.rt w.rh

def exceptionalCost := 60*w.ru+4*w.rt+18*w.rh+w.mm1

def last : Prop := w.ru ≠ 0 ∨ w.rt ≠ 0 ∨ w.rh ≠ 0 ∨ w.mm1 ≠ 0

instance : Decidable w.last := by unfold last; infer_instance

def valid (s : Shape) (d : ℤ) : Prop :=
  (w.hh ≠ 0 → s.a = 3) ∧ (w.triangle ≠ 0 → s.N7 ≤ 2) ∧ (w.ub ≠ 0 → 0 ≤ d)

instance (s : Shape) (d : ℤ) : Decidable (w.valid s d) := by unfold valid; infer_instance

theorem lower {s : Shape} {d : ℤ} (L : Branch G s d) (v : w.valid s d)
    (p : w.last → d = 2 ∧ G.redMass = 124) :
    2*((∑ i, bill G w.r.w i)-(∑ i, Rate.correction G w.r i)+w.exceptionalCost) ≤
      2*Ledger.eval L.toLabel (w.lines s d)+w.mm1*Ledger.eval L.toLabel singleBlue := by
  let l := L.toLabel
  have a : 0 ≤ (w.hh:ℤ)*Ledger.eval l (displacement s) := by
    by_cases h : w.hh = 0
    · simp [h]
    exact mul_nonneg (Int.natCast_nonneg _) (l.dispEval (v.1 h))
  have b : 0 ≤ (w.triangle:ℤ)*Ledger.eval l (triPart s (triCost d)) := by
    by_cases h : w.triangle = 0
    · simp [h]
    rw [triEval]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_nonneg (by decide) (L.triangleBound (v.2.1 h)))
  have c : (w.ub:ℤ)*Ledger.eval l (peakBudget s d) = 0 := by
    by_cases h : w.ub = 0
    · simp [h]
    rw [show Ledger.eval l (peakBudget s d) = 0 from peakEval G L (v.2.2 h),mul_zero]
  have q : 2*Ledger.eval l (lastRed s w.ru w.rt w.rh)+w.mm1*Ledger.eval l singleBlue =
      2*w.exceptionalCost := by
    by_cases h : w.last
    · obtain ⟨z,r⟩ := p h
      rw [lastEval G L z r,singleEval,(L.specialRed z r).2.2.1,exceptionalCost]; ring
    simp only [last,not_or,ne_eq,not_not] at h
    obtain ⟨u,t,r,m⟩ := h
    rw [lastRed,l.pts]
    simp [u,t,r,m,exceptionalCost]
  have g := mul_nonneg (Int.natCast_nonneg w.htri) l.selectedEval
  simp only [lines,Ledger.add,Ledger.smul,L.toLabel.ledger,w.identitiesZero G]
  linarith only [a,b,c,q,g,l.packed w.pk,fourthEval G l w.r]

end Dual
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
