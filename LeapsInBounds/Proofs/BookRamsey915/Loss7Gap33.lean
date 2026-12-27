module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data33

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data33
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  556805441826025952 +
  n.c*(16146178193240 + (-383851167408)*n.l3 + (28632610874938)*n.l4 + (98496088924218)*n.l5 + (539375613104)*n.h2 + (592184276)*n.h3 + (27050658014)*n.h4 + (211523258012)*n.h5) +
  n.l3*(433662452182082 + (178708652)*n.l3 + (960715054164)*n.l4 + (1116373925114)*n.l5 + (-58878590989270)*n.h2 + (-62106363253246)*n.h3 + (-62159280200854)*n.h4 + (-59346965301166)*n.h5) +
  n.l4*(4402903118375936 + (2414623461018)*n.l4 + (5050998386060)*n.l5 + (-667387410299490)*n.h2 + (-695531145464524)*n.h3 + (-713305518005828)*n.h4 + (-712593349362802)*n.h5) +
  n.l5*(4208488181155824 + (4829068213170)*n.l5 + (-730597358482968)*n.h2 + (-827106399066730)*n.h3 + (-924570129929000)*n.h4 + (-923200914504136)*n.h5) +
  n.h2*(-81311212949273150 + (251727208553982)*n.h2 + (748139432201498)*n.h3 + (999775389094634)*n.h4 + (735443388659022)*n.h5) +
  n.h3*(-83147468516381296 + (511377833035064)*n.h3 + (1273759585039846)*n.h4 + (1008964610859034)*n.h5) +
  n.h4*(-84971848732554738 + (776257199433894)*n.h4 + (1272606827121682)*n.h5) +
  n.h5*(-83222067815043244 + (527300193672686)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data33
