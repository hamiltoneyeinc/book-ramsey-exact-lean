module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data12

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data12
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  23293829527870278636 +
  n.c*(1181795427034007808 + (-16752991490618232)*n.l3 + (-21269648318165552)*n.l4 + (4066617240650535276)*n.l5 + (-14307965222975216)*n.h2 + (2171473116)*n.h3 + (-25854066250555360)*n.h4 + (465270492767968)*n.h5) +
  n.l3*(-3286593108611821764 + (1392199140)*n.l3 + (1387803472)*n.l4 + (150756187205944464)*n.l5 + (610231980954589928)*n.h2 + (495839423815737772)*n.h3 + (722731142258495168)*n.h4 + (904893777437015312)*n.h5) +
  n.l4*(-7663695643802740632 + (713593520)*n.l4 + (417029534429012048)*n.l5 + (943470765965941048)*n.h2 + (1030209289728819188)*n.h3 + (1216120927370562320)*n.h4 + (1256247713952439432)*n.h5) +
  n.l5*(-40766526724642489952 + (812540955239978528)*n.l5 + (-2594277917143138556)*n.h2 + (-2060335266599524284)*n.h3 + (-1536777364397666796)*n.h4 + (-1723511497524969136)*n.h5) +
  n.h2*(-10159705187821966942 + (662543067254615448)*n.h2 + (1724417406391223600)*n.h3 + (2030798002390127280)*n.h4 + (2346417719916567184)*n.h5) +
  n.h3*(-15611336441091963654 + (1488632486597747136)*n.h3 + (3187551862598566840)*n.h4 + (3572008990258719856)*n.h5) +
  n.h4*(-18614083666005173280 + (2152702813544046732)*n.h4 + (4594872267405378912)*n.h5) +
  n.h5*(-23121297710837067412 + (2994963093284882468)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data12
