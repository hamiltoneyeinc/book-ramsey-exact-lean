module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data28

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data28
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  560588998462785432 +
  n.c*(-448641681786692 + (378869728)*n.c + (122379288047612)*n.l3 + (238311592364860)*n.l4 + (254161117293204)*n.l5 + (76234653137764)*n.h2 + (5078873939166)*n.h3 + (6520084407614)*n.h4 + (-1296749648802)*n.h5) +
  n.l3*(-2636517556742110 + (1136609190)*n.l3 + (2273218368)*n.l4 + (40662024860132)*n.l5 + (281164921035546)*n.h2 + (148956261016328)*n.h3 + (150399176398532)*n.h4 + (142584047255894)*n.h5) +
  n.l4*(-3798848881610890 + (1136609178)*n.l4 + (19011441564816)*n.l5 + (253320858255428)*n.h2 + (98878580856606)*n.h3 + (103205053784906)*n.h4 + (130746498480900)*n.h5) +
  n.l5*(18520210454802736 + (174626808798830)*n.l5 + (527728654102020)*n.h2 + (969486395551392)*n.h3 + (1132250192079116)*n.h4 + (961012265306594)*n.h5) +
  n.h2*(-78938331188871394 + (203260060074372)*n.h2 + (627032654868546)*n.h3 + (806991475976130)*n.h4 + (797989308155632)*n.h5) +
  n.h3*(-82867600457324524 + (561659783231148)*n.h3 + (1394343871053992)*n.h4 + (1375735038533348)*n.h5) +
  n.h4*(-86730035775890920 + (919525657796686)*n.h4 + (1777721852600606)*n.h5) +
  n.h5*(-88189975277813656 + (906726096420564)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data28
