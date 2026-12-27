module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data8

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data8
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  103415238912636 +
  n.c*(37747860243834 + (22)*n.l3 + (8241112070698)*n.l4 + (71491602416762)*n.l5 + (-285381013920)*n.h2 + (-869872767408)*n.h3 + (-872081016112)*n.h4 + (-872081016112)*n.h5) +
  n.l3*(-21684374010938 + (1168051316740)*n.l3 + (900314823878)*n.l4 + (-12)*n.l5 + (6339794224168)*n.h2 + (3796182441302)*n.h3 + (4051399682056)*n.h4 + (3353669561088)*n.h5) +
  n.l4*(-152154390608862 + (1253471222758)*n.l4 + (2585481905168)*n.l5 + (9947750571718)*n.h2 + (10687467010756)*n.h3 + (10874137680902)*n.h4 + (11168158089970)*n.h5) +
  n.l5*(-688438093840222 + (2076786435770)*n.l5 + (4248888467420)*n.h2 + (12198229141556)*n.h3 + (20582567536042)*n.h4 + (20582567536000)*n.h5) +
  n.h2*(-144676990183520 + (11742472718454)*n.h2 + (22650626634920)*n.h3 + (35646709890024)*n.h4 + (51894593190626)*n.h5) +
  n.h3*(-224945487534308 + (23004090051480)*n.h3 + (59357959100582)*n.h4 + (76645100083840)*n.h5) +
  n.h4*(-350437228299480 + (42653387161366)*n.h4 + (112811509356418)*n.h5) +
  n.h5*(-548355447714536 + (79340893399948)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data8
