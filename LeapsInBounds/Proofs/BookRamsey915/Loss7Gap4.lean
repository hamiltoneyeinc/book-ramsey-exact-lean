module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data4

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data4
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  4444408424437800 +
  n.c*(1357087000584172 + (60023895752238)*n.c + (29940925557738)*n.l3 + (328479573828652)*n.l4 + (211701010660484)*n.l5 + (-152048253553856)*n.h2 + (-225903879551410)*n.h3 + (-250742282508820)*n.h4 + (-253390749833310)*n.h5) +
  n.l3*(-64090476735262 + (11026871558212)*n.l3 + (9733504852530)*n.l4 + (24581458014940)*n.l5 + (-32970340329960)*n.h2 + (-15481570894036)*n.h3 + (-27592987061472)*n.h4 + (-34722111687026)*n.h5) +
  n.l4*(-2565683220857388 + (28941040518032)*n.l4 + (157472447747318)*n.l5 + (193269069456016)*n.h2 + (208471268921772)*n.h3 + (184342396143292)*n.h4 + (158676372474940)*n.h5) +
  n.l5*(-4227951823842402 + (247564652933106)*n.l5 + (365203403736454)*n.h2 + (465437874045784)*n.h3 + (517639570985038)*n.h4 + (537115231921798)*n.h5) +
  n.h2*(-1401748754643626 + (97876772359524)*n.h2 + (328501555960784)*n.h3 + (446413449924526)*n.h4 + (701943739177758)*n.h5) +
  n.h3*(-2594326248804344 + (271923943979340)*n.h3 + (697728719097248)*n.h4 + (968985162443492)*n.h5) +
  n.h4*(-3649411685695448 + (463286175983656)*n.h4 + (1200404605087238)*n.h5) +
  n.h5*(-5483410019034208 + (737540073242864)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data4
