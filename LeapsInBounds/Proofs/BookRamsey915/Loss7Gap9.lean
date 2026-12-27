module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data9

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data9
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  -153891816026396 +
  n.c*(22023940074310 + (724809798018)*n.l3 + (14548391177298)*n.l4 + (79731694981946)*n.l5 + (1617471018716)*n.h2 + (1618316194372)*n.h3 + (3328028630672)*n.h4 + (5457715295372)*n.h5) +
  n.l3*(-1853055741174 + (809054982636)*n.l3 + (-862335587564)*n.l4 + (-1176039948350)*n.l5 + (2739323391522)*n.h2 + (-1025981307954)*n.h3 + (-1362900076108)*n.h4 + (-2182065963578)*n.h5) +
  n.l4*(-114872138182084 + (-854384836608)*n.l4 + (-357483637376)*n.l5 + (636830823248)*n.h2 + (-749565206676)*n.h3 + (-3438953879828)*n.h4 + (-2808906233142)*n.h5) +
  n.l5*(-627424545912192 + (1576064685498)*n.l5 + (-28490340394318)*n.h2 + (-25001874407248)*n.h3 + (-26956846722764)*n.h4 + (-25864634461690)*n.h5) +
  n.h2*(-59633072673522 + (1587012043450)*n.h2 + (8009822280690)*n.h3 + (23121856021516)*n.h4 + (24505730117724)*n.h5) +
  n.h3*(-129990477966286 + (14635461876746)*n.h3 + (41362068056834)*n.h4 + (38202778913288)*n.h5) +
  n.h4*(-242435993544572 + (31717002745852)*n.h4 + (74015722704568)*n.h5) +
  n.h5*(-278400210254756 + (51118770923216)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data9
