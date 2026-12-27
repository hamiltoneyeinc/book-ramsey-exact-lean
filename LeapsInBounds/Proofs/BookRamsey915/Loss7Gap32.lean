module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data32

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data32
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  36369042129617247915536 +
  n.c*(908396248005397552 + (1325165721143344)*n.c + (-38629115605435072)*n.l3 + (1174454598296248032)*n.l4 + (5479923271826779248)*n.l5 + (-2650331442291808)*n.h2 + (152804063423676944)*n.h3 + (153646973838456944)*n.h4 + (545882069183155254)*n.h5) +
  n.l3*(29548656877780385424 + (5300663380478768)*n.l3 + (130097479971050856)*n.l4 + (14135099967241216)*n.l5 + (-4094033720288179952)*n.h2 + (-4302853671274473032)*n.h3 + (-4266630977259925520)*n.h4 + (-4162750468094653644)*n.h5) +
  n.l4*(316491530212299364960 + (288543961550679360)*n.l4 + (323913027656151872)*n.l5 + (-47293686790687099904)*n.h2 + (-48413646437834738224)*n.h3 + (-48340358139390919920)*n.h4 + (-48949723609789506562)*n.h5) +
  n.l5*(404347921655282228928 + (35337744649923472)*n.l5 + (-66979345484884327600)*n.h2 + (-72586309552481976664)*n.h3 + (-75777320318052013936)*n.h4 + (-76843764846776308680)*n.h5) +
  n.h2*(-5312314198964601393708 + (16400334823826716488)*n.h2 + (49166997202427001240)*n.h3 + (65506336976734458400)*n.h4 + (46671161226033528570)*n.h5) +
  n.h3*(-5431211715328406768744 + (33446529863941709024)*n.h3 + (83254671511223603048)*n.h4 + (66888029611739880218)*n.h5) +
  n.h4*(-5550064266210849541986 + (50897319595792388106)*n.h4 + (88617984799493604582)*n.h5) +
  n.h5*(-5437684741806631692114 + (42295286591274860740)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data32
