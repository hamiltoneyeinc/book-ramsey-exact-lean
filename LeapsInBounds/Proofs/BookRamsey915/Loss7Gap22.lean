module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data22

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data22
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  229175969970472 +
  n.c*(22502561342740 + (307531576)*n.c + (-102347906644)*n.l3 + (-102809204012)*n.l4 + (5380770611228)*n.l5 + (-802669483546)*n.h2 + (319697608420)*n.h3 + (319236308700)*n.h4 + (1382779730080)*n.h5) +
  n.l3*(-37488495801042 + (230648650)*n.l3 + (330988477378)*n.l4 + (865674915916)*n.l5 + (7212246452112)*n.h2 + (8340955596176)*n.h3 + (8773755426146)*n.h4 + (13310713530766)*n.h5) +
  n.l4*(-49328937491986 + (-303814638516)*n.l4 + (-698851689714)*n.l5 + (9702589602648)*n.h2 + (11411598885478)*n.h3 + (10817039474640)*n.h4 + (18774878644470)*n.h5) +
  n.l5*(-108590211745914 + (3690378726)*n.l5 + (6953236662688)*n.h2 + (5595056878912)*n.h3 + (8382556823782)*n.h4 + (15897638519130)*n.h5) +
  n.h2*(-206189741541734 + (19283862136068)*n.h2 + (58384287635122)*n.h3 + (74703995944724)*n.h4 + (64501268514714)*n.h5) +
  n.h3*(-371425744352432 + (45541274866004)*n.h3 + (93999382407972)*n.h4 + (95074600739770)*n.h5) +
  n.h4*(-412174423769790 + (57029615567752)*n.h4 + (115843227323956)*n.h5) +
  n.h5*(-454671880253930 + (74633150864058)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data22
