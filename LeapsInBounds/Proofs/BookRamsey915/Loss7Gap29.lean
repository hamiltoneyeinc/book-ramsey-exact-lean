module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data29

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data29
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  2019137502943232 +
  n.c*(-127023448548848 + (-59098178060)*n.l3 + (125226490938)*n.l4 + (25991997668)*n.l5 + (19818116125462)*n.h2 + (20923356256754)*n.h3 + (20905131092886)*n.h4 + (23741993524774)*n.h5) +
  n.l3*(-29499546598226 + (1065164986)*n.l3 + (-487273454880)*n.l4 + (-35220129878)*n.l5 + (4877765347940)*n.h2 + (5983685429628)*n.h3 + (8197174634672)*n.h4 + (9852026838280)*n.h5) +
  n.l4*(-33933545071790 + (-734174946780)*n.l4 + (-1182594186100)*n.l5 + (6121279563546)*n.h2 + (8241873595226)*n.h3 + (7684659708274)*n.h4 + (19957413395084)*n.h5) +
  n.l5*(-62734838656980 + (872593823880)*n.l5 + (8177219963880)*n.h2 + (13587491480530)*n.h3 + (11816838391044)*n.h4 + (25509643835484)*n.h5) +
  n.h2*(-399685404900330 + (15582177858958)*n.h2 + (47562301236952)*n.h3 + (48423544949200)*n.h4 + (54649448495924)*n.h5) +
  n.h3*(-543063291376278 + (37965604887822)*n.h3 + (70524989002452)*n.h4 + (78505686583992)*n.h5) +
  n.h4*(-560122341763276 + (42934782616018)*n.h4 + (105886996132260)*n.h5) +
  n.h5*(-704047257260950 + (88009434095574)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data29
