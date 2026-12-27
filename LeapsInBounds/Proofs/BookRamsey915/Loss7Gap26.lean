module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data26

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data26
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  557435142472400612 +
  n.c*(17100451646038 + (-226227593244)*n.l3 + (39748422502930)*n.l4 + (259055302404894)*n.l5 + (505188637648)*n.h2 + (-406754324)*n.h3 + (622981818686)*n.h5) +
  n.l3*(449587059051452 + (1007887015072)*n.l4 + (3847919888904)*n.l5 + (-61446904135982)*n.h2 + (-64749773635172)*n.h3 + (-64749977012334)*n.h4 + (-64888542408298)*n.h5) +
  n.l4*(3992797052305474 + (2820693147654)*n.l4 + (11747027981340)*n.l5 + (-618193418301840)*n.h2 + (-658175156748194)*n.h3 + (-697007815049848)*n.h4 + (-698876760505910)*n.h5) +
  n.l5*(-1305876352665626 + (13958315069866)*n.l5 + (-216391905252340)*n.h2 + (-471556299024554)*n.h3 + (-461484578941892)*n.h4 + (-463976506216636)*n.h5) +
  n.h2*(-81393902635757844 + (251790831000356)*n.h2 + (747628365978382)*n.h3 + (995165465019260)*n.h4 + (731786432082886)*n.h5) +
  n.h3*(-83249674467836728 + (512747505473568)*n.h3 + (1276976807213342)*n.h4 + (1007604857613240)*n.h5) +
  n.h4*(-85058619193700792 + (778848237417932)*n.h4 + (1266203639100252)*n.h5) +
  n.h5*(-83292417915050334 + (515740628377278)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data26
