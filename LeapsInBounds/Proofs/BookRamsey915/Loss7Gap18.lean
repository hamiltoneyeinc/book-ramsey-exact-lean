module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data18

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data18
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  558201518529123168 +
  n.c*(20379901181448 + (2031847916)*n.c + (-2545228432)*n.l3 + (81884741130914)*n.l4 + (163167290617394)*n.l5 + (538507614620)*n.h2 + (-4405949506)*n.h3 + (1123764290960)*n.h4 + (1825027756110)*n.h5) +
  n.l3*(572130817992586 + (1149687632)*n.l3 + (-603955963010)*n.l4 + (513155316920)*n.l5 + (-78603940795820)*n.h2 + (-82977765686666)*n.h3 + (-85236897249210)*n.h4 + (-86642215261120)*n.h5) +
  n.l4*(2995017524224340 + (8477937586474)*n.l4 + (4018571747264)*n.l5 + (-521255285734862)*n.h2 + (-594855579155248)*n.h3 + (-679971162250988)*n.h4 + (-682382144011640)*n.h5) +
  n.l5*(2420731252369062 + (7586525831826)*n.l5 + (-579225594506828)*n.h2 + (-729794328357694)*n.h3 + (-726204785706256)*n.h4 + (-729014833622504)*n.h5) +
  n.h2*(-81492405550048980 + (250463887895716)*n.h2 + (747349569289218)*n.h3 + (992022227447108)*n.h4 + (686415415169490)*n.h5) +
  n.h3*(-83379659102372438 + (515124999203726)*n.h3 + (1282465299120416)*n.h4 + (987448356514408)*n.h5) +
  n.h4*(-85194820996045756 + (781583202727164)*n.h4 + (1261439249987146)*n.h5) +
  n.h5*(-83177912917154580 + (502691170634244)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data18
