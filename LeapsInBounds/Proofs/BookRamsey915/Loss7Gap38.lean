module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data38

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data38
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  809821822603504 +
  n.c*(10706797842946 + (285297892)*n.c + (-855892924)*n.l3 + (-1283839652)*n.l4 + (34550984790504)*n.l5 + (1436498540254)*n.h2 + (2407471814492)*n.h3 + (1188270902148)*n.h4 + (1742123382492)*n.h5 + (2643833727292)*n.f3 + (4254368023534)*n.f4) +
  n.l3*(-25562285064538 + (425724349884)*n.l3 + (2068407778)*n.l4 + (6740603460364)*n.l5 + (6943380833300)*n.h2 + (5026588365328)*n.h3 + (4815681582934)*n.h4 + (6651063140664)*n.h5 + (851135120008)*n.f3 + (-423405219278)*n.f4) +
  n.l4*(-171853403059800 + (2139730248)*n.l4 + (-283799856050)*n.l5 + (27963829363378)*n.h2 + (34345301459438)*n.h3 + (31532847126952)*n.h4 + (37892633915170)*n.h5 + (3737580322798)*n.f3 + (2736698310236)*n.f4) +
  n.l5*(-886440144785880 + (19750042657384)*n.l5 + (62098778035452)*n.h2 + (-7160711024298)*n.h3 + (9250479352998)*n.h4 + (6701384974242)*n.h5 + (7648256292568)*n.f3 + (30973412475072)*n.f4) +
  n.h2*(-499469180259020 + (46977392660922)*n.h2 + (100073671243314)*n.h3 + (116175960510504)*n.h4 + (136115299047458)*n.h5 + (81205257033520)*n.f3 + (171277498050214)*n.f4) +
  n.h3*(-562114067058464 + (65084802415562)*n.h3 + (130966022384764)*n.h4 + (141212544635648)*n.h5 + (33091611818776)*n.f3 + (162419045357988)*n.f4) +
  n.h4*(-824997564513254 + (81735916243410)*n.h4 + (179794200729140)*n.h5 + (263247629207554)*n.f3 + (357104244789158)*n.f4) +
  n.h5*(-819590403348034 + (109277714241586)*n.h5 + (60375136935276)*n.f3 + (257541012585236)*n.f4) +
  n.f3*(-358492665985800 + (85605078671904)*n.f3 + (499392422120336)*n.f4) +
  n.f4*(-1730750479169906 + (859112063067318)*n.f4)

theorem exactGap (n : Counts)  :
    charge form.maxima (n.table 1) + offset form 22 = gap n := by
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data38
