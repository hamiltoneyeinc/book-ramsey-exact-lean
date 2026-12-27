module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data11

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data11
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  233184336659708 +
  n.c*(16656977206272 + (670671982800)*n.l4 + (61190212328386)*n.l5 + (634217869002)*n.h2 + (916367464000)*n.h3 + (1858620717888)*n.h4 + (519138707440)*n.h5) +
  n.l3*(-42102197874096 + (746689439896)*n.l4 + (7939516176284)*n.h2 + (6015058839914)*n.h3 + (9249631048066)*n.h4 + (7910149037618)*n.h5) +
  n.l4*(-108005228011364 + (1865271692190)*n.l4 + (203910079272)*n.l5 + (11931989870042)*n.h2 + (8962410130668)*n.h3 + (17107808523624)*n.h4 + (4036872449300)*n.h5) +
  n.l5*(-442926378862622 + (-45117784708224)*n.h2 + (-110126080416384)*n.h3 + (-101419971759448)*n.h4 + (-101106360552232)*n.h5) +
  n.h2*(-145310368225624 + (10041666265482)*n.h2 + (25001626028728)*n.h3 + (28795121445146)*n.h4 + (34328173817286)*n.h5) +
  n.h3*(-218840641073820 + (21421056622264)*n.h3 + (46157220979916)*n.h4 + (50727090547194)*n.h5) +
  n.h4*(-286965371960264 + (33590536587972)*n.h4 + (76267038427988)*n.h5) +
  n.h5*(-295058907265666 + (43941629796834)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data11
