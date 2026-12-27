module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data19

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data19
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  562906762529867448 +
  n.c*(18703192294092 + (81586949771188)*n.l4 + (275711149531658)*n.l5 + (810586795310)*n.h2 + (1249706622)*n.h3 + (1573116636)*n.h4 + (2495837730766)*n.h5) +
  n.l3*(486459900047894 + (15369251414)*n.l3 + (44)*n.l4 + (20470726321196)*n.l5 + (-67039840884208)*n.h2 + (-69501035956968)*n.h3 + (-67846518151200)*n.h4 + (-62058874530944)*n.h5) +
  n.l4*(3354956052598160 + (38)*n.l4 + (43387536807630)*n.l5 + (-587133565364810)*n.h2 + (-625462485993250)*n.h3 + (-625462809403440)*n.h4 + (-617969283220760)*n.h5) +
  n.l5*(-905502660122670 + (71466174993814)*n.l5 + (-255305779382112)*n.h2 + (-391765919941016)*n.h3 + (-391766405056258)*n.h4 + (-376786619822366)*n.h5) +
  n.h2*(-82195150250563212 + (254486596207320)*n.h2 + (763699746815104)*n.h3 + (1026325270550874)*n.h4 + (794040779063448)*n.h5) +
  n.h3*(-84079248403101796 + (518798166755856)*n.h3 + (1310326685811182)*n.h4 + (1087405146369302)*n.h5) +
  n.h4*(-86025129396846144 + (796376521667972)*n.h4 + (1373913345741196)*n.h5) +
  n.h5*(-84520116435456566 + (592724178692462)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data19
