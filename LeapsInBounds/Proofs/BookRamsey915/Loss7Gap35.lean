module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data35

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data35
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  547623276746672252 +
  n.c*(-568395132047310 + (2745886980)*n.c + (122373811373006)*n.l3 + (245488363002352)*n.l4 + (254200563479970)*n.l5 + (98550629150490)*n.h2 + (6470257082262)*n.h3 + (7833175291374)*n.h4 + (-1351476689292)*n.h5) +
  n.l3*(-2318053984740214 + (20226942244)*n.l3 + (-46148906735616)*n.l4 + (10690571411032)*n.l5 + (278012474238838)*n.h2 + (85996662240994)*n.h3 + (87373206799836)*n.h4 + (104403892093940)*n.h5) +
  n.l4*(26205594034135256 + (2197739339234)*n.l4 + (-97486432941480)*n.l5 + (301715772626376)*n.h2 + (759080863638662)*n.h3 + (547638497505760)*n.h4 + (304538174009814)*n.h5) +
  n.l5*(19942149899411042 + (174894885455504)*n.l5 + (425248130669442)*n.h2 + (964956166568118)*n.h3 + (1140160469459942)*n.h4 + (960656739344142)*n.h5) +
  n.h2*(-76120531233496170 + (203983818531160)*n.h2 + (576176464015300)*n.h3 + (730683198779628)*n.h4 + (769908516766204)*n.h5) +
  n.h3*(-80738657078561864 + (573467147783880)*n.h3 + (1416123845719650)*n.h4 + (1426959604508662)*n.h5) +
  n.h4*(-85138593407806504 + (949442983683192)*n.h4 + (1886953008332828)*n.h5) +
  n.h5*(-87289546671733288 + (972118062160332)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data35
