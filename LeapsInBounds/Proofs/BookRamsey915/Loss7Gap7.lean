module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data7

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data7
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  274014532953588 +
  n.c*(76646330089018 + (4743290713334)*n.c + (-6219696946814)*n.l3 + (14175018401746)*n.l4 + (300037298032062)*n.l5 + (-1456183672718)*n.h2 + (-11281351178356)*n.h3 + (-16024727703834)*n.h4 + (-20487388638400)*n.h5) +
  n.l3*(-28473255692998 + (1761366219320)*n.l3 + (1823025576074)*n.l4 + (1823197201186)*n.l5 + (1920836885436)*n.h2 + (9078974026914)*n.h3 + (8210744769572)*n.h4 + (9317578488258)*n.h5) +
  n.l4*(-217568227915134 + (184356898868)*n.l4 + (522081574142)*n.l5 + (-3046336213102)*n.h2 + (14515728034720)*n.h3 + (12214015302002)*n.h4 + (10754449342140)*n.h5) +
  n.l5*(-2042135047746614 + (368607501678)*n.l5 + (-9243135396310)*n.h2 + (14865035622194)*n.h3 + (19872639315568)*n.h4 + (26673168376196)*n.h5) +
  n.h2*(-137353046060222 + (8204156342146)*n.h2 + (25824755332060)*n.h3 + (32471852412254)*n.h4 + (39310831190364)*n.h5) +
  n.h3*(-313160300306794 + (32121529521710)*n.h3 + (79538050500868)*n.h4 + (106143317589130)*n.h5) +
  n.h4*(-426671097461568 + (53234332743366)*n.h4 + (140757968910412)*n.h5) +
  n.h5*(-609152251364760 + (102985503952304)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data7
