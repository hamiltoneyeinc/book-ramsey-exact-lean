module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data30

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data30
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  1182402386498844 +
  n.c*(10149313308770 + (944111390)*n.c + (-84206403788)*n.l3 + (982384244116)*n.l4 + (505397743172)*n.l5 + (-107365568406)*n.h2 + (1089621491650)*n.h3 + (1035758828418)*n.h4 + (1034561066040)*n.h5) +
  n.l3*(-42577018928372 + (2590719012)*n.l3 + (-2225834780828)*n.l4 + (-32764755088)*n.l5 + (7286997526432)*n.h2 + (8328674607744)*n.h3 + (9700527741018)*n.h4 + (11529826831064)*n.h5) +
  n.l4*(-42921514783994 + (-3450466118518)*n.l4 + (-4761780026116)*n.l5 + (8850580321800)*n.h2 + (9996485114186)*n.h3 + (9430414036032)*n.h4 + (13063063828744)*n.h5) +
  n.l5*(-81761985474412 + (142273739100)*n.l5 + (12370908249906)*n.h2 + (17043348212154)*n.h3 + (14842392670564)*n.h4 + (22579563850254)*n.h5) +
  n.h2*(-424189987503916 + (32769030279120)*n.h2 + (97929605202744)*n.h3 + (96920851222190)*n.h4 + (98192601516944)*n.h5) +
  n.h3*(-653339544494988 + (66738659869048)*n.h3 + (134004640711340)*n.h4 + (131757028267764)*n.h5) +
  n.h4*(-671900329857052 + (73798334793094)*n.h4 + (142443692024098)*n.h5) +
  n.h5*(-668653745876036 + (74462544875240)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data30
