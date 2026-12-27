module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data16

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data16
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  552516645875110952 +
  n.c*(57322957304296 + (-443380080520)*n.l3 + (1797778222946)*n.l4 + (284778725686152)*n.l5 + (601709984)*n.h2 + (2672749980800)*n.h3) +
  n.l3*(556106469142842 + (444121366948)*n.l3 + (3726696228420)*n.l4 + (500267403550)*n.l5 + (-78817582036528)*n.h2 + (-82533623354966)*n.h3 + (-78375202555476)*n.h4 + (-78153512515216)*n.h5) +
  n.l4*(5829130960433662 + (1815868265674)*n.l4 + (-3063256898378)*n.l5 + (-837943544502652)*n.h2 + (-845996454311604)*n.h3 + (-845138207576474)*n.h4 + (-846935985799420)*n.h5) +
  n.l5*(1843182047225540 + (6321176983240)*n.l5 + (-752690115556406)*n.h2 + (-756416911454524)*n.h3 + (-777662770558240)*n.h4 + (-779463522647632)*n.h5) +
  n.h2*(-80778828765937038 + (247848978512582)*n.h2 + (739147907223572)*n.h3 + (1054108868110400)*n.h4 + (1260593393605828)*n.h5) +
  n.h3*(-82452778917549204 + (506570769390624)*n.h3 + (1364242177330040)*n.h4 + (1527870218391376)*n.h5) +
  n.h4*(-8759863769457626 + (945854480349600)*n.h4 + (1808810653505116)*n.h5) +
  n.h5*(-16045632387700316 + (1105119909398032)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data16
