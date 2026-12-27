module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data13

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data13
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  69310008165216 +
  n.c*(5075989152698 + (192091036)*n.c + (-59955381240)*n.l3 + (-1152546216)*n.l4 + (7537629421924)*n.l5 + (7253561677016)*n.h2 + (10948132514610)*n.h3 + (12269150133904)*n.h4 + (10820284011600)*n.h5) +
  n.l3*(-59891323724240 + (1866489084)*n.l3 + (5149425912466)*n.l4 + (11668265949798)*n.l5 + (11245168047574)*n.h2 + (15144911001442)*n.h3 + (19914417377372)*n.h4 + (25369934283682)*n.h5) +
  n.l4*(-229303484677700 + (7954645847904)*n.l4 + (22225059432830)*n.l5 + (38386533857392)*n.h2 + (35301720840336)*n.h3 + (50101424341756)*n.h4 + (62237159777792)*n.h5) +
  n.l5*(-524146357264306 + (20306534822948)*n.l5 + (78226669678448)*n.h2 + (52356170912450)*n.h3 + (58688955225506)*n.h4 + (87366973231696)*n.h5) +
  n.h2*(-231613382824894 + (24540077551780)*n.h2 + (85366543002394)*n.h3 + (114996062754862)*n.h4 + (146083988516308)*n.h5) +
  n.h3*(-472010447832466 + (64733216445106)*n.h3 + (157922571797816)*n.h4 + (188622952987374)*n.h5) +
  n.h4*(-668393065598796 + (107497772707348)*n.h4 + (248384513440772)*n.h5) +
  n.h5*(-830337660919516 + (165353388962252)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data13
