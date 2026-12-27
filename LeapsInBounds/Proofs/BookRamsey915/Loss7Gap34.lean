module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data34

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data34
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  36933644963454182213984 +
  n.c*(335388992477303280 + (635485888)*n.c + (402930876221343512)*n.l3 + (5908462001143309856)*n.l4 + (11395739257154889344)*n.l5 + (56384200349102576)*n.h2 + (-186805568)*n.h3 + (-3155026560)*n.h4 + (219818662995033584)*n.h5) +
  n.l3*(24282448938890744288 + (1395653584)*n.l3 + (2790600752)*n.l4 + (1784996449226158272)*n.l5 + (-3539894316610180904)*n.h2 + (-4274783030188497984)*n.h3 + (-4274783029236593296)*n.h4 + (-4163589661967057392)*n.h5) +
  n.l4*(195878558145109023192 + (2156568736)*n.l4 + (3759141353404406256)*n.l5 + (-35524561179484338528)*n.h2 + (-40929147248203302688)*n.h3 + (-40929147240062058768)*n.h4 + (-40486941848069665296)*n.h5) +
  n.l5*(-9078634513184084720 + (8222391804309197576)*n.l5 + (-8559059788731416088)*n.h2 + (-24136165879176699032)*n.h3 + (-24136165877220965152)*n.h4 + (-23179338214786372536)*n.h5) +
  n.h2*(-5388136304326345470592 + (16667167741004927014)*n.h2 + (49748564186274816696)*n.h3 + (66438338177112157880)*n.h4 + (51739379364515317696)*n.h5) +
  n.h3*(-5514169440430887911834 + (33891218457671657488)*n.h3 + (84599304774504896216)*n.h4 + (71168292038870519496)*n.h5) +
  n.h4*(-5638683095786878848774 + (50927480793824375190)*n.h4 + (89278075552500523748)*n.h5) +
  n.h5*(-5552113438403817662686 + (40498721267660897266)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data34
