module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data23

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data23
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  1191833399019480 +
  n.c*(17984179901908 + (300896664)*n.c + (-134410663288)*n.l3 + (264482580390)*n.l4 + (137473412780)*n.l5 + (-1013190141434)*n.h2 + (2018552810)*n.h3 + (1625171676)*n.h4 + (126312477410)*n.h5) +
  n.l3*(-46881192978566 + (8086725098)*n.l3 + (-529801093948)*n.l4 + (12472526968)*n.l5 + (8083645593912)*n.h2 + (9146028858892)*n.h3 + (9564718630454)*n.h4 + (11929750592384)*n.h5) +
  n.l4*(-71116113974048 + (-191044594862)*n.l4 + (-1070665174622)*n.l5 + (11549061228366)*n.h2 + (13288894451366)*n.h3 + (14677942705754)*n.h4 + (23813117912866)*n.h5) +
  n.l5*(-94666170116664 + (76511933796)*n.l5 + (15415171625668)*n.h2 + (19914218517784)*n.h3 + (19322632140184)*n.h4 + (29855267006572)*n.h5) +
  n.h2*(-443346661141564 + (34854226411840)*n.h2 + (99461713378328)*n.h3 + (97699150371366)*n.h4 + (98965061973526)*n.h5) +
  n.h3*(-655787898583218 + (66522760905450)*n.h3 + (131574823785480)*n.h4 + (128183292241588)*n.h5) +
  n.h4*(-666173063713622 + (73270278903640)*n.h4 + (140532670401694)*n.h5) +
  n.h5*(-667537046956356 + (73253825957948)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data23
