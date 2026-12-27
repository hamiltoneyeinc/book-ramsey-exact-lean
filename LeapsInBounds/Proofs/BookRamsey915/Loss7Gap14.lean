module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data14

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data14
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  336860639420844 +
  n.c*(24452597338332 + (3420933928)*n.c + (-4533350436)*n.l3 + (-229874739844)*n.l4 + (61176250488506)*n.l5 + (1046425238322)*n.h2 + (2409912308488)*n.h3 + (2271389858832)*n.h4 + (3166954852032)*n.h5) +
  n.l3*(-49755010158730 + (4474769626)*n.l3 + (-399018931882)*n.l4 + (1532935599970)*n.l5 + (9464546964318)*n.h2 + (10035377497576)*n.h3 + (11838305100620)*n.h4 + (12665610681384)*n.h5) +
  n.l4*(-59691541890536 + (-399330513548)*n.l4 + (1865378795872)*n.l5 + (12514894794410)*n.h2 + (13681270010422)*n.h3 + (19192591638088)*n.h4 + (21539679370898)*n.h5) +
  n.l5*(-476088070289150 + (4486833201198)*n.l5 + (-44235852688282)*n.h2 + (-99151547140130)*n.h3 + (-88335550900834)*n.h4 + (-92051922009342)*n.h5) +
  n.h2*(-286770364388440 + (25063499252636)*n.h2 + (66761834709260)*n.h3 + (70801939511176)*n.h4 + (73819264767308)*n.h5) +
  n.h3*(-436235047496024 + (50221407552968)*n.h3 + (101884171176968)*n.h4 + (101186604435352)*n.h5) +
  n.h4*(-478500661775312 + (64199412928156)*n.h4 + (125537650272856)*n.h5) +
  n.h5*(-510550190863784 + (75112098918692)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data14
