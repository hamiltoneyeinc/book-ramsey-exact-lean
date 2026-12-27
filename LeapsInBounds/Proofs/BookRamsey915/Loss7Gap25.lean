module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data25

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data25
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  36397631088990471169856 +
  n.c*(941414397608469216 + (880164230432784)*n.c + (-36159354880009696)*n.l3 + (1509292432041852720)*n.l4 + (5864805393188573000)*n.l5 + (-2200403729916280)*n.h2 + (155218207516759904)*n.h3 + (164411432891406024)*n.h4 + (1129954530102646918)*n.h5) +
  n.l3*(27340902102055681816 + (5280963378920784)*n.l3 + (-85337945381468864)*n.l4 + (-45637503344665608)*n.l5 + (-3787746688246571776)*n.h2 + (-3995394505253343832)*n.h3 + (-3973669408802210896)*n.h4 + (-4025312256851911318)*n.h5) +
  n.l4*(306528582865684318144 + (-139889081898088064)*n.l4 + (-270817917395473056)*n.l5 + (-46063329705949999312)*n.h2 + (-47637396363188682376)*n.h3 + (-47635783441677651104)*n.h4 + (-49378802691781914096)*n.h5) +
  n.l5*(430864515520059600960 + (-74851920374673536)*n.l5 + (-71511026065781898648)*n.h2 + (-75098467058847133000)*n.h3 + (-74669486566567236592)*n.h4 + (-77327895281464519958)*n.h5) +
  n.h2*(-5316946105643755294016 + (16477466424249945816)*n.h2 + (49397432505448692352)*n.h3 + (65811953251493509784)*n.h4 + (48866409468400614238)*n.h5) +
  n.h3*(-5436510145350095144504 + (33611765816006774424)*n.h3 + (83664111317723136184)*n.h4 + (69125985152167124860)*n.h5) +
  n.h4*(-5555961062095357651232 + (51161514458259740976)*n.h4 + (90709828502863168986)*n.h5) +
  n.h5*(-5461972957377501976576 + (44838860367249756512)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data25
