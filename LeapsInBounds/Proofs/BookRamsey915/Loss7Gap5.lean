module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data5

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data5
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  4675677065588088 +
  n.c*(887025373537224 + (15945594551738)*n.c + (5056121579948)*n.l3 + (115323790600780)*n.l4 + (108944451855694)*n.l5 + (-116285035880070)*n.h2 + (-133813637686040)*n.h3 + (-142825567883860)*n.h4 + (-149396698320432)*n.h5) +
  n.l3*(322145597877728 + (533217147748)*n.l3 + (-315304416752)*n.l4 + (-2298587492556)*n.l5 + (-54702866724188)*n.h2 + (-56797690557684)*n.h3 + (-60780944159698)*n.h4 + (-64258396406130)*n.h5) +
  n.l4*(-1398672101704514 + (3403690862224)*n.l4 + (74904227698122)*n.l5 + (125169064171804)*n.h2 + (56697105330180)*n.h3 + (27495823211126)*n.h4 + (433449985066)*n.h5) +
  n.l5*(-4060074638948756 + (111829312739400)*n.l5 + (454433836351352)*n.h2 + (466364430165470)*n.h3 + (476240511123540)*n.h4 + (416777017820422)*n.h5) +
  n.h2*(-1927435875413196 + (174296067270300)*n.h2 + (531366195486196)*n.h3 + (695107868813344)*n.h4 + (858373836900770)*n.h5) +
  n.h3*(-3327549235664932 + (372269086755192)*n.h3 + (923150354709052)*n.h4 + (1103344705065012)*n.h5) +
  n.h4*(-4584725635459140 + (561623024940176)*n.h4 + (1309950964923146)*n.h5) +
  n.h5*(-5841927522301168 + (763553417909152)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data5
