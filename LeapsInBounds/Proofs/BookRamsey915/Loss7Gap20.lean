module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data20

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data20
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  576722491345069720 +
  n.c*(-290212837348288 + (237787254)*n.c + (72989867723576)*n.l3 + (167343130394456)*n.l4 + (284826666223392)*n.l5 + (42271895866374)*n.h2 + (2490219756682)*n.h3 + (4745484022694)*n.h4 + (-1424781404110)*n.h5) +
  n.l3*(-1646775493365558 + (455519990)*n.l3 + (14484962407860)*n.l4 + (-12995093608006)*n.l5 + (190849674970688)*n.h2 + (109484293423734)*n.h3 + (111740150506312)*n.h4 + (106595675469584)*n.h5) +
  n.l4*(-1847256779064786 + (471638802375672)*n.l4 + (-173572450049396)*n.l5 + (44400126055900)*n.h2 + (-92033682615916)*n.h3 + (-93403434984566)*n.h4 + (-80296609193144)*n.h5) +
  n.l5*(16398764208569410 + (-3629835768)*n.l5 + (640786034815636)*n.h2 + (867505350582182)*n.h3 + (947568287949452)*n.h4 + (730391810421970)*n.h5) +
  n.h2*(-82350914339990996 + (237485664951962)*n.h2 + (729701840288850)*n.h3 + (958259111700094)*n.h4 + (877561134968676)*n.h5) +
  n.h3*(-85656555816673700 + (567961810443368)*n.h3 + (1417547993767152)*n.h4 + (1337261371582582)*n.h5) +
  n.h4*(-88899401970300728 + (910536364776534)*n.h4 + (1701429073708122)*n.h5) +
  n.h5*(-89313935201177550 + (819255655372656)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data20
