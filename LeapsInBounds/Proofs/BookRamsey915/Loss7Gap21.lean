module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data21

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data21
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  2635631385388950732 +
  n.c*(-1483608638713795136 + (411082272)*n.c + (-1233255860)*n.l3 + (-3960103430663344)*n.l4 + (666750631875752608)*n.l5 + (409238197380080208)*n.h2 + (789592345822918816)*n.h3 + (1186397027356976864)*n.h4 + (1063577199862940704)*n.h5) +
  n.l3*(-3562540066789176388 + (1233251808)*n.l3 + (377721942240943134)*n.l4 + (880507954971660014)*n.l5 + (796204531671468000)*n.h2 + (637560281698537858)*n.h3 + (742466706426333978)*n.h4 + (985065500045535962)*n.h5) +
  n.l4*(-14053671338081245472 + (440675596701105232)*n.l4 + (1425514564616798744)*n.l5 + (2566244905104181720)*n.h2 + (1997029787370933808)*n.h3 + (2403519184207538800)*n.h4 + (2707618864785835072)*n.h5) +
  n.l5*(-35210212006565980312 + (1330764589364961560)*n.l5 + (4976948213409939848)*n.h2 + (3556398715717771824)*n.h3 + (2209520957889664048)*n.h4 + (3600319738499791688)*n.h5) +
  n.h2*(-9620478952243147012 + (1418716758547727056)*n.h2 + (4241306630244676324)*n.h3 + (6955195100087302152)*n.h4 + (8945860261148750360)*n.h5) +
  n.h3*(-17949528028601340244 + (2738990332391120176)*n.h3 + (8287089911861920080)*n.h4 + (10186541643228312208)*n.h5) +
  n.h4*(-39336886478072320612 + (6257752153776627240)*n.h4 + (14274133089272464836)*n.h5) +
  n.h5*(-47925481947598561722 + (9359713610130331718)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data21
