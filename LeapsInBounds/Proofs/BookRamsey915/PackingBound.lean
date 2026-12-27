module
public import LeapsInBounds.Proofs.BookRamsey915.LowLines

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

def packLimit (s : Shape) (j : Axis) (e r : ℤ) :=
  (2*s.H j-s.B j-r+inside s j j)/e

def packLine (s : Shape) (j : Axis) (e : ℤ) :=
  normalLow j (fun p => if bit p.mask j = 0 ∧ p.e j = e then -1 else 0)
    (packLimit s j e)

def packLines (s : Shape) (w : ℤ → ℤ → ℕ) :=
  axes fun j =>
    Ledger.scale (w (s.H j) 1) (packLine s j 1)+
    Ledger.scale (w (s.H j) 2) (packLine s j 2)+
    Ledger.scale (w (s.H j) 3) (packLine s j 3)

namespace Label
variable {G} {s : Shape} (L : Label G s)

lemma limitEval (j : Axis) (e : ℤ) (p : 0 < e) : 0 ≤ Ledger.eval L (packLine s j e) := by
  let i := L.atLow j
  have f (v) (_ : v ∈ normals G) :
      -((if bit (L.star v).mask j = 0 ∧ (L.star v).e j = e then -1 else 0)*e) ≤
        G.E i v-G.A i v*G.E i v := by
    simp only [star,L.mark,G.symm v (L.atLow j),G.E_symm v (L.atLow j)]
    change -((if G.A i v = 0 ∧ G.E i v = e then -1 else 0)*e) ≤ _
    split
    next t => simp [t.1,t.2]
    simpa [blue] using blueNN G i v
  have a := sum_le_sum f
  rw [sum_neg_distrib,← sum_mul,sum_sub_distrib,L.external,L.redExternal] at a
  have b : ∑ k, G.A i (L.atLow k)*G.E i (L.atLow k) = inside s j j := by
    rw [inside,three_sum]
    exact sum_congr rfl fun k _ => by unfold i; rw [L.lowAdj,L.lowEdge,mul_comm]
  rw [b] at a
  unfold i at a
  rw [L.lowWeight,L.lowB] at a
  rw [packLine,L.nl,packLimit]
  have h := (Int.le_ediv_iff_mul_le p).mpr (show
      -(∑ v ∈ normals G, if bit (L.star v).mask j = 0 ∧ (L.star v).e j = e then -1 else 0)*e ≤
      2*s.H j-s.B j-G.red (L.atLow j)+inside s j j by rw [neg_mul]; linarith only [a])
  omega

lemma packed (w : ℤ → ℤ → ℕ) : 0 ≤ Ledger.eval L (packLines s w) := by
  have f (j : Axis) (e : ℤ) (p : 0 < e) :=
    mul_nonneg (Int.natCast_nonneg (w (s.H j) e)) (L.limitEval j e p)
  simp only [packLines,axes,Ledger.add,Ledger.smul]
  repeat' first | apply add_nonneg | exact f _ _ (by decide)

end Label
end LeapsInBounds.Proofs.BookRamsey915.BookGraph.Cert.Triples
