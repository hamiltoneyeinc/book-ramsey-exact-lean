module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data15

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data15
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  124456777074185977876 +
  n.c*(1737703142548241220 + (5166862820)*n.c + (-8715961334118676)*n.l3 + (71211829992940090)*n.l4 + (4013348549565966178)*n.l5 + (-57292880583546428)*n.h2 + (4904636950420536)*n.h3 + (-13382038932)*n.h4 + (134298713116693394)*n.h5) +
  n.l3*(-10403422639586985192 + (4357978845722544)*n.l3 + (-1007828079137440)*n.l4 + (-2015640681678812)*n.l5 + (1667815174740877796)*n.h2 + (1914650585031881432)*n.h3 + (1913706553772809484)*n.h4 + (1852038630211844508)*n.h5) +
  n.l4*(-13821745943034822964 + (11940369546)*n.l4 + (-89811477049221926)*n.l5 + (2113091384448703582)*n.h2 + (2170269840881152036)*n.h3 + (2427844980472242366)*n.h4 + (2239502215230445314)*n.h5) +
  n.l5*(-42107838096883889700 + (26147906536303160)*n.l5 + (-1143672743190453674)*n.h2 + (-1293942673337211996)*n.h3 + (-978401911591562614)*n.h4 + (-1076008040553131608)*n.h5) +
  n.h2*(-39153238770395041012 + (2524310617636817152)*n.h2 + (7218379487273115216)*n.h3 + (9012859131383720932)*n.h4 + (9611946401149466686)*n.h5) +
  n.h3*(-55533891568450797794 + (5011175247534633372)*n.h3 + (11661416648584618496)*n.h4 + (11982590451138744436)*n.h5) +
  n.h4*(-67607996459972927130 + (7153138833557450884)*n.h4 + (14584094590699093498)*n.h5) +
  n.h5*(-71673272706487585326 + (7799791667665360098)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data15
