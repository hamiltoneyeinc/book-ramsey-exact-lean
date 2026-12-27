module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data24

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data24
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  552908448072495816 +
  n.c*(43988134545624 + (46295441832)*n.c + (-1142268665778)*n.l3 + (2074546403276)*n.l4 + (325494529864776)*n.l5 + (-193791275812)*n.h2 + (1837076238538)*n.h3 + (-277772651004)*n.h4 + (-370363534672)*n.h5) +
  n.l3*(569513138267598 + (1034698599772)*n.l3 + (3102776416890)*n.l4 + (3375242783292)*n.l5 + (-80411750245836)*n.h2 + (-83490747905310)*n.h3 + (-79090566826912)*n.h4 + (-78480947782648)*n.h5) +
  n.l4*(5762745951724762 + (3109982167822)*n.l4 + (6577107436858)*n.l5 + (-829420143607334)*n.h2 + (-834835866108438)*n.h3 + (-828969505902304)*n.h4 + (-828664597267232)*n.h5) +
  n.l5*(2005398582934660 + (7935049570720)*n.l5 + (-894034850963152)*n.h2 + (-899001605497012)*n.h3 + (-888112965547844)*n.h4 + (-888248599259328)*n.h5) +
  n.h2*(-80809129205591322 + (247338365787702)*n.h2 + (738330524525758)*n.h3 + (1053027123968524)*n.h4 + (1259203070407472)*n.h5) +
  n.h3*(-82503735315611880 + (507518636114076)*n.h3 + (1364835953819142)*n.h4 + (1529116484831760)*n.h5) +
  n.h4*(-8796937446547520 + (946271139326106)*n.h4 + (1809921744109132)*n.h5) +
  n.h5*(-16101576010541180 + (1105860636467376)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data24
