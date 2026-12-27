module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data27

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data27
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  36932847491842466651760 +
  n.c*(337979098998461352 + (60173344)*n.c + (573231616316359552)*n.l3 + (6097203468872523416)*n.l4 + (11649150707645403104)*n.l5 + (143630494946953568)*n.h2 + (-240695936)*n.h3 + (-361040064)*n.h4 + (216902209699187488)*n.h5) +
  n.l3*(18286401319767067656 + (562678096)*n.l3 + (722092416)*n.l4 + (1862171593901217224)*n.l5 + (-2882364691219533456)*n.h2 + (-3676916046698446768)*n.h3 + (-3676916046457754928)*n.h4 + (-3460013836036478096)*n.h5) +
  n.l4*(195550151725651529264 + (541560096)*n.l4 + (4817411155853291160)*n.l5 + (-36167220373494894688)*n.h2 + (-39415492409614893952)*n.h3 + (-39415492409253856960)*n.h4 + (-38764785778351085984)*n.h5) +
  n.l5*(-24953404354643572384 + (9416256661161463760)*n.l5 + (-6999802183255578944)*n.h2 + (-22219683828971812576)*n.h3 + (-22219683822631816656)*n.h4 + (-20918270561187316304)*n.h5) +
  n.h2*(-5389060376170922214118 + (16590370564163203640)*n.h2 + (49771315579631427920)*n.h3 + (66486745464148842368)*n.h4 + (51207425517216694708)*n.h5) +
  n.h3*(-5515344794760813034446 + (34074693266018760816)*n.h3 + (85041317806596778192)*n.h4 + (70813082049833852436)*n.h5) +
  n.h4*(-5640354131376636298990 + (51178780324465920112)*n.h4 + (88918309287508189288)*n.h5) +
  n.h5*(-5549465747186375389456 + (39599074603607508280)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data27
