module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data6

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data6
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  60768185721348 +
  n.c*(72879102153172 + (3086556460384)*n.c + (2172924631746)*n.l3 + (17967070621604)*n.l4 + (292282401103926)*n.l5 + (-3680975190180)*n.h2 + (-7471653024072)*n.h3 + (-10931592770216)*n.h4 + (-13571287361348)*n.h5) +
  n.l3*(6179506213882 + (2552521358202)*n.l3 + (4116476864394)*n.l4 + (4684586447010)*n.l5 + (-5049024093972)*n.h2 + (-8570190021186)*n.h3 + (-8651501364628)*n.h4 + (-10293720583378)*n.h5) +
  n.l4*(-162360869816496 + (7293562102862)*n.l4 + (3710099708090)*n.l5 + (-13221906483546)*n.h2 + (-15555356159240)*n.h3 + (-42136253841392)*n.h4 + (-46718164784838)*n.h5) +
  n.l5*(-1823337342959550 + (3494616914508)*n.l5 + (6828999510166)*n.h2 + (16609639243728)*n.h3 + (23036217205698)*n.h4 + (25717564830566)*n.h5) +
  n.h2*(-121677542326830 + (10747057553674)*n.h2 + (28639297615572)*n.h3 + (37581123808916)*n.h4 + (45117473298802)*n.h5) +
  n.h3*(-276093943613618 + (31327062546834)*n.h3 + (73750351750946)*n.h4 + (94034817700896)*n.h5) +
  n.h4*(-373966212087712 + (47074317241686)*n.h4 + (114197348772566)*n.h5) +
  n.h5*(-533813670236218 + (78027306010418)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data6
