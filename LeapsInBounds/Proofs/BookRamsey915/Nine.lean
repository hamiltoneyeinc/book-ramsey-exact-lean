module
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case0C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case2C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case3C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Case4C14

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

private lemma close9B0 (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9)
    (b : doubles G = 0) (n : Counts) (v : n.Valid 9 0)
    (rep : Represents G (n.table 9 0)) (c : n.c = G.cleans.card) : False := by
  have range := v.clean
  have a : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  have r : sweep 9 0 n.c Loss9Block0.rejects = true := by
    rcases a with e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact Loss9Case0C1.swept
    · rw [e]; exact Loss9Case0C2.swept
    · rw [e]; exact Loss9Case0C3.swept
    · rw [e]; exact Loss9Case0C4.swept
    · rw [e]; exact Loss9Case0C5.swept
    · rw [e]; exact Loss9Case0C6.swept
    · rw [e]; exact Loss9Case0C7.swept
    · rw [e]; exact Loss9Case0C8.swept
    · rw [e]; exact Loss9Case0C9.swept
    · rw [e]; exact Loss9Case0C10.swept
    · rw [e]; exact Loss9Case0C11.swept
    · rw [e]; exact Loss9Case0C12.swept
    · rw [e]; exact Loss9Case0C13.swept
    · rw [e]; exact Loss9Case0C14.swept
  exact Loss9Block0.reject G t b n v rep c (sweep_ok v r)

private lemma close9B1 (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9)
    (b : doubles G = 1) (n : Counts) (v : n.Valid 9 1)
    (rep : Represents G (n.table 9 1)) (c : n.c = G.cleans.card) : False := by
  have range := v.clean
  have a : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  have r : sweep 9 1 n.c Loss9Block1.rejects = true := by
    rcases a with e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact Loss9Case1C1.swept
    · rw [e]; exact Loss9Case1C2.swept
    · rw [e]; exact Loss9Case1C3.swept
    · rw [e]; exact Loss9Case1C4.swept
    · rw [e]; exact Loss9Case1C5.swept
    · rw [e]; exact Loss9Case1C6.swept
    · rw [e]; exact Loss9Case1C7.swept
    · rw [e]; exact Loss9Case1C8.swept
    · rw [e]; exact Loss9Case1C9.swept
    · rw [e]; exact Loss9Case1C10.swept
    · rw [e]; exact Loss9Case1C11.swept
    · rw [e]; exact Loss9Case1C12.swept
    · rw [e]; exact Loss9Case1C13.swept
    · rw [e]; exact Loss9Case1C14.swept
  exact Loss9Block1.reject G t b n v rep c (sweep_ok v r)

private lemma close9B2 (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9)
    (b : doubles G = 2) (n : Counts) (v : n.Valid 9 2)
    (rep : Represents G (n.table 9 2)) (c : n.c = G.cleans.card) : False := by
  have range := v.clean
  have a : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  have r : sweep 9 2 n.c Loss9Block2.rejects = true := by
    rcases a with e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact Loss9Case2C1.swept
    · rw [e]; exact Loss9Case2C2.swept
    · rw [e]; exact Loss9Case2C3.swept
    · rw [e]; exact Loss9Case2C4.swept
    · rw [e]; exact Loss9Case2C5.swept
    · rw [e]; exact Loss9Case2C6.swept
    · rw [e]; exact Loss9Case2C7.swept
    · rw [e]; exact Loss9Case2C8.swept
    · rw [e]; exact Loss9Case2C9.swept
    · rw [e]; exact Loss9Case2C10.swept
    · rw [e]; exact Loss9Case2C11.swept
    · rw [e]; exact Loss9Case2C12.swept
    · rw [e]; exact Loss9Case2C13.swept
    · rw [e]; exact Loss9Case2C14.swept
  exact Loss9Block2.reject G t b n v rep c (sweep_ok v r)

private lemma close9B3 (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : -G.T 23 = 9)
    (b : doubles G = 3) (n : Counts) (v : n.Valid 9 3)
    (rep : Represents G (n.table 9 3)) (c : n.c = G.cleans.card) : False := by
  have range := v.clean
  have a : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  have r : sweep 9 3 n.c Loss9Block3.rejects = true := by
    rcases a with e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact Loss9Case3C1.swept
    · rw [e]; exact Loss9Case3C2.swept
    · rw [e]; exact Loss9Case3C3.swept
    · rw [e]; exact Loss9Case3C4.swept
    · rw [e]; exact Loss9Case3C5.swept
    · rw [e]; exact Loss9Case3C6.swept
    · rw [e]; exact Loss9Case3C7.swept
    · rw [e]; exact Loss9Case3C8.swept
    · rw [e]; exact Loss9Case3C9.swept
    · rw [e]; exact Loss9Case3C10.swept
    · rw [e]; exact Loss9Case3C11.swept
    · rw [e]; exact Loss9Case3C12.swept
    · rw [e]; exact Loss9Case3C13.swept
    · rw [e]; exact Loss9Case3C14.swept
  exact Loss9Block3.reject G t b n v rep c (sweep_ok v r)

private lemma close9B4 (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (_ : -G.T 23 = 9)
    (_ : doubles G = 4) (n : Counts) (v : n.Valid 9 4)
    (_ : Represents G (n.table 9 4)) (_ : n.c = G.cleans.card) : False := by
  have range := v.clean
  have a : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  have r : sweep 9 4 n.c Loss9Block4.rejects = true := by
    rcases a with e|e|e|e|e|e|e|e|e|e|e|e|e|e
    · rw [e]; exact Loss9Case4C1.swept
    · rw [e]; exact Loss9Case4C2.swept
    · rw [e]; exact Loss9Case4C3.swept
    · rw [e]; exact Loss9Case4C4.swept
    · rw [e]; exact Loss9Case4C5.swept
    · rw [e]; exact Loss9Case4C6.swept
    · rw [e]; exact Loss9Case4C7.swept
    · rw [e]; exact Loss9Case4C8.swept
    · rw [e]; exact Loss9Case4C9.swept
    · rw [e]; exact Loss9Case4C10.swept
    · rw [e]; exact Loss9Case4C11.swept
    · rw [e]; exact Loss9Case4C12.swept
    · rw [e]; exact Loss9Case4C13.swept
    · rw [e]; exact Loss9Case4C14.swept
  exact Bool.false_ne_true (sweep_ok v r)

theorem exclude_nine (G : BookGraph (4 * 9 + 13) 9 (9 + 6)) (t : G.T 23 = -9) : False := by
  have a : -G.T 23 = 9 := by omega
  have := double_range G
  obtain ⟨n,v,rep,c⟩ := Round.census G (by omega)
  rw [a] at v rep
  have cases : doubles G = 0 ∨ doubles G = 1 ∨ doubles G = 2 ∨ doubles G = 3 ∨ doubles G = 4 := by omega
  rcases cases with b|b|b|b|b <;> rw [b] at v rep
  · exact close9B0 G a b n v rep c
  · exact close9B1 G a b n v rep c
  · exact close9B2 G a b n v rep c
  · exact close9B3 G a b n v rep c
  · exact close9B4 G a b n v rep c

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
