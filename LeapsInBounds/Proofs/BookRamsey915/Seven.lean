module
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data0
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data1
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data36
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data37
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data39
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data40
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data42
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data43
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data44
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case0C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case1C14
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C1
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C2
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C3
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C4
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C5
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C6
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C7
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C8
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C9
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C10
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C11
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C12
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C13
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Case2C14

@[expose] public section
open Finset
namespace LeapsInBounds.Proofs.BookRamsey915.BookGraph
open Cert Seven

set_option maxHeartbeats 3000000
variable (G : BookGraph (4 * 9 + 13) 9 (9 + 6))

private lemma limit7 (t : G.T 23 = -7) : 0 ≤ doubles G ∧ doubles G ≤ 3 := by
  have h (i) (_ : i ∈ univ) : (if G.low i = 2 then (2:ℤ) else 0) ≤ G.low i := by
    have := G.range_low rfl i; split <;> omega
  have a := sum_le_sum h
  rw [← sum_filter,sum_const,nsmul_eq_mul,G.low_sum] at a
  change doubles G * 2 ≤ -G.T 23 at a
  exact ⟨Int.natCast_nonneg _,by omega⟩

private lemma middle0 (t : G.T 23 = -7) (b : doubles G = 0) (s : signature G = 22) : False := by
  obtain ⟨n,v,rep⟩ := SevenProfiles.census G t
  rw [b] at v rep
  have range := v
  unfold SevenProfiles.Counts.valid at range
  have cases : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact Loss7Case0C1.exclude G t b s n e v rep
  · exact Loss7Case0C2.exclude G t b s n e v rep
  · exact Loss7Case0C3.exclude G t b s n e v rep
  · exact Loss7Case0C4.exclude G t b s n e v rep
  · exact Loss7Case0C5.exclude G t b s n e v rep
  · exact Loss7Case0C6.exclude G t b s n e v rep
  · exact Loss7Case0C7.exclude G t b s n e v rep
  · exact Loss7Case0C8.exclude G t b s n e v rep
  · exact Loss7Case0C9.exclude G t b s n e v rep
  · exact Loss7Case0C10.exclude G t b s n e v rep
  · exact Loss7Case0C11.exclude G t b s n e v rep
  · exact Loss7Case0C12.exclude G t b s n e v rep
  · exact Loss7Case0C13.exclude G t b s n e v rep
  · exact Loss7Case0C14.exclude G t b s n e v rep

private lemma middle1 (t : G.T 23 = -7) (b : doubles G = 1) (s : signature G = 22) : False := by
  obtain ⟨n,v,rep⟩ := SevenProfiles.census G t
  rw [b] at v rep
  have range := v
  unfold SevenProfiles.Counts.valid at range
  have cases : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact Loss7Case1C1.exclude G t b s n e v rep
  · exact Loss7Case1C2.exclude G t b s n e v rep
  · exact Loss7Case1C3.exclude G t b s n e v rep
  · exact Loss7Case1C4.exclude G t b s n e v rep
  · exact Loss7Case1C5.exclude G t b s n e v rep
  · exact Loss7Case1C6.exclude G t b s n e v rep
  · exact Loss7Case1C7.exclude G t b s n e v rep
  · exact Loss7Case1C8.exclude G t b s n e v rep
  · exact Loss7Case1C9.exclude G t b s n e v rep
  · exact Loss7Case1C10.exclude G t b s n e v rep
  · exact Loss7Case1C11.exclude G t b s n e v rep
  · exact Loss7Case1C12.exclude G t b s n e v rep
  · exact Loss7Case1C13.exclude G t b s n e v rep
  · exact Loss7Case1C14.exclude G t b s n e v rep

private lemma middle2 (t : G.T 23 = -7) (b : doubles G = 2) (s : signature G = 22) : False := by
  obtain ⟨n,v,rep⟩ := SevenProfiles.census G t
  rw [b] at v rep
  have range := v
  unfold SevenProfiles.Counts.valid at range
  have cases : n.c = 1 ∨ n.c = 2 ∨ n.c = 3 ∨ n.c = 4 ∨ n.c = 5 ∨ n.c = 6 ∨ n.c = 7 ∨ n.c = 8 ∨ n.c = 9 ∨ n.c = 10 ∨ n.c = 11 ∨ n.c = 12 ∨ n.c = 13 ∨ n.c = 14 := by omega
  rcases cases with e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact Loss7Case2C1.exclude G t b s n e v rep
  · exact Loss7Case2C2.exclude G t b s n e v rep
  · exact Loss7Case2C3.exclude G t b s n e v rep
  · exact Loss7Case2C4.exclude G t b s n e v rep
  · exact Loss7Case2C5.exclude G t b s n e v rep
  · exact Loss7Case2C6.exclude G t b s n e v rep
  · exact Loss7Case2C7.exclude G t b s n e v rep
  · exact Loss7Case2C8.exclude G t b s n e v rep
  · exact Loss7Case2C9.exclude G t b s n e v rep
  · exact Loss7Case2C10.exclude G t b s n e v rep
  · exact Loss7Case2C11.exclude G t b s n e v rep
  · exact Loss7Case2C12.exclude G t b s n e v rep
  · exact Loss7Case2C13.exclude G t b s n e v rep
  · exact Loss7Case2C14.exclude G t b s n e v rep

theorem exclude_seven (t : G.T 23 = -7) : False := by
  obtain ⟨z,h⟩ := Top.evenSign G
  change signature G = 2*z at h
  have sig : signature G ≤ 20 ∨ 24 ≤ signature G ∨ signature G = 22 := by omega
  have := limit7 G t
  have cases : doubles G = 0 ∨ doubles G = 1 ∨ doubles G = 2 ∨ doubles G = 3 := by omega
  rcases cases with b|b|b|b <;> rcases sig with a|a|a
  · have r := Loss7Data0.ok
    have q := Loss7Data0.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonpos_left a (by decide +kernel : Loss7Data0.form.mult ≤ 0)
  · have r := Loss7Data1.ok
    have q := Loss7Data1.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonneg_left a (by decide +kernel : 0 ≤ Loss7Data1.form.mult)
  · exact middle0 G t b a
  · have r := Loss7Data36.ok
    have q := Loss7Data36.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonpos_left a (by decide +kernel : Loss7Data36.form.mult ≤ 0)
  · have r := Loss7Data37.ok
    have q := Loss7Data37.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonneg_left a (by decide +kernel : 0 ≤ Loss7Data37.form.mult)
  · exact middle1 G t b a
  · have r := Loss7Data39.ok
    have q := Loss7Data39.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonpos_left a (by decide +kernel : Loss7Data39.form.mult ≤ 0)
  · have r := Loss7Data40.ok
    have q := Loss7Data40.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonneg_left a (by decide +kernel : 0 ≤ Loss7Data40.form.mult)
  · exact middle2 G t b a
  · have r := Loss7Data42.ok
    have q := Loss7Data42.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonpos_left a (by decide +kernel : Loss7Data42.form.mult ≤ 0)
  · have r := Loss7Data43.ok
    have q := Loss7Data43.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    exact mul_le_mul_of_nonneg_left a (by decide +kernel : 0 ≤ Loss7Data43.form.mult)
  · have r := Loss7Data44.ok
    have q := Loss7Data44.allProfiles
    rw [← b] at r q
    apply universal7 G t r q
    rw [a]

end LeapsInBounds.Proofs.BookRamsey915.BookGraph
