module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data2

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data2
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  32073004123175764 +
  n.c*(9557010145596754 + (479797018386460)*n.c + (-247203192181054)*n.l3 + (-442586762893892)*n.l4 + (-713106073314932)*n.l5 + (-741035619675150)*n.h2 + (-1693606885146724)*n.h3 + (-1929687040252474)*n.h4 + (-2053598205268540)*n.h5) +
  n.l3*(-4414183196897768 + (19236179159932)*n.l3 + (99437889246228)*n.l4 + (91384184904914)*n.l5 + (223811624973456)*n.h2 + (1158066161792750)*n.h3 + (1166424010802326)*n.h4 + (1178187485205142)*n.h5) +
  n.l4*(-9040193317481072 + (199305673127172)*n.l4 + (469544701528692)*n.l5 + (776040137052588)*n.h2 + (1558465923629980)*n.h3 + (1519106635069656)*n.h4 + (1498319355721732)*n.h5) +
  n.l5*(-14024910005138066 + (298586108153212)*n.l5 + (1408815709588292)*n.h2 + (2453467406005666)*n.h3 + (2460077607958102)*n.h4 + (2457978112011854)*n.h5) +
  n.h2*(-6292968177978644 + (271034931951908)*n.h2 + (1321374742581224)*n.h3 + (1688666678728216)*n.h4 + (2048775442805328)*n.h5) +
  n.h3*(-14555806036753080 + (1412533072933216)*n.h3 + (3467129349907444)*n.h4 + (3961438059992964)*n.h5) +
  n.h4*(-17781543582864940 + (2059767099122544)*n.h4 + (4492521556006564)*n.h5) +
  n.h5*(-20919171270837716 + (2734289972141708)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data2
