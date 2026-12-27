module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data41

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data41
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  1995734676183496 +
  n.c*(-368880747232 + (2302694006)*n.c + (-5151367600)*n.l3 + (26922694125188)*n.l4 + (136075057056074)*n.l5 + (16333079619186)*n.h2 + (15604483199500)*n.h3 + (14734797470496)*n.h4 + (10384721312068)*n.h5 + (32373498165814)*n.f3 + (18492179755288)*n.f4) +
  n.l3*(-51117428433172 + (1124202391544)*n.l3 + (5634470368492)*n.l4 + (8647110273336)*n.l5 + (25885784248890)*n.h2 + (22483227535366)*n.h3 + (23232896737230)*n.h4 + (13600902875744)*n.h5 + (3949534007048)*n.f3 + (-12606065984310)*n.f4) +
  n.l4*(-650092174598724 + (9017494512596)*n.l4 + (32686207525606)*n.l5 + (87589177206230)*n.h2 + (110873913370942)*n.h3 + (111209640991076)*n.h4 + (101105857134442)*n.h5 + (-39140544639266)*n.f3 + (-44751693572712)*n.f4) +
  n.l5*(-2714617897348830 + (28742117170436)*n.l5 + (190457895484400)*n.h2 + (204098894177306)*n.h3 + (220718018421232)*n.h4 + (201343875367466)*n.h5 + (75921073915170)*n.f3 + (-25190168971934)*n.f4) +
  n.h2*(-1162501261692896 + (96974059000584)*n.h2 + (226476956502906)*n.h3 + (313592398793862)*n.h4 + (465693482080366)*n.h5 + (34695982323754)*n.f3 + (303714233645892)*n.f4) +
  n.h3*(-1727913902631956 + (199085800937400)*n.h3 + (496718565650022)*n.h4 + (692162749277652)*n.h5 + (118142994529098)*n.f3 + (414763875355424)*n.f4) +
  n.h4*(-2340150777786380 + (332684203528192)*n.h4 + (770144179066622)*n.h5 + (359692291445240)*n.f3 + (539887075579812)*n.f4) +
  n.h5*(-2641490383008850 + (488095668497378)*n.h5 + (229193734782420)*n.f3 + (477534236358038)*n.f4) +
  n.f3*(-831676066151642 + (-11958256494126)*n.f3 + (326087499444116)*n.f4) +
  n.f4*(-2225817124663262 + (492833888397528)*n.f4)

theorem exactGap (n : Counts)  :
    charge form.maxima (n.table 2) + offset form 22 = gap n := by
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data41
