module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data10

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data10
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  13895162858360 +
  n.c*(19197624938284 + (330327000)*n.c + (-330327004)*n.l3 + (10618310311728)*n.l4 + (74463017636472)*n.l5 + (1420460224312)*n.h2 + (1420894950864)*n.h3 + (3170589637414)*n.h4 + (1359508991924)*n.h5) +
  n.l3*(-24486085821724 + (1488438996250)*n.l3 + (2370721824930)*n.l4 + (119393173934)*n.l5 + (5325350422488)*n.h2 + (2647845517470)*n.h3 + (2746625384080)*n.h4 + (9857101535152)*n.h5) +
  n.l4*(-113291749396852 + (2350556447316)*n.l4 + (1345197736286)*n.l5 + (-1187842208494)*n.h2 + (1726431814086)*n.h3 + (-1799247694364)*n.h4 + (8962874384268)*n.h5) +
  n.l5*(-561647279073850 + (1238722466)*n.l5 + (-59976085853334)*n.h2 + (-56443653996224)*n.h3 + (-58808265497800)*n.h4 + (-45483392870606)*n.h5) +
  n.h2*(-130322206572850 + (9747361490718)*n.h2 + (21907553700794)*n.h3 + (25923617153448)*n.h4 + (33084336298848)*n.h5) +
  n.h3*(-183738668040660 + (19721495377420)*n.h3 + (40345897463850)*n.h4 + (50885730905680)*n.h5) +
  n.h4*(-220889543111742 + (24710033142164)*n.h4 + (61176521340508)*n.h5) +
  n.h5*(-296207681981904 + (46854006744852)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data10
