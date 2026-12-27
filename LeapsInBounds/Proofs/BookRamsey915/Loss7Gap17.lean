module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data17

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data17
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  556873548793589048 +
  n.c*(14373078230752 + (9051008272)*n.c + (-44536620376)*n.l3 + (39482070390840)*n.l4 + (271293965752958)*n.l5 + (-21896237134)*n.h2 + (2423439593736)*n.h3 + (4207392085344)*n.h4 + (17315260067556)*n.h5) +
  n.l3*(460218964952580 + (53416390162)*n.l3 + (-2067817330276)*n.l4 + (185760647760)*n.l5 + (-64413253457156)*n.h2 + (-68018923170730)*n.h3 + (-69986470880792)*n.h4 + (-70321730967190)*n.h5) +
  n.l4*(4381576754093624 + (-2850634143692)*n.l4 + (-6951349992222)*n.l5 + (-679859523455376)*n.h2 + (-716478800371172)*n.h3 + (-721264906703054)*n.h4 + (-752513323369052)*n.h5) +
  n.l5*(526744687029370 + (160762885920)*n.l5 + (-524532258849196)*n.h2 + (-583484703870856)*n.h3 + (-581828545169158)*n.h4 + (-617406543271856)*n.h5) +
  n.h2*(-81337527493713030 + (250686034693784)*n.h2 + (751139570119384)*n.h3 + (1000432938224942)*n.h4 + (735053454196184)*n.h5) +
  n.h3*(-83154526089113872 + (511550363937380)*n.h3 + (1272689478362808)*n.h4 + (1039555018875816)*n.h5) +
  n.h4*(-84995983227379350 + (785629403268504)*n.h4 + (1390286546667762)*n.h5) +
  n.h5*(-83496869186804352 + (679798428924284)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data17
