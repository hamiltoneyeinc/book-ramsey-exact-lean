module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data3

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data3
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  21822356633190596 +
  n.c*(4621623564133738 + (128415948945748)*n.c + (-155076006378192)*n.l3 + (-272378960369656)*n.l4 + (-430731651979138)*n.l5 + (-380187226059212)*n.h2 + (-738145559219506)*n.h3 + (-868653591808038)*n.h4 + (-960534974146206)*n.h5) +
  n.l3*(-1749285010730336 + (50245321606686)*n.l3 + (68396080237346)*n.l4 + (157332336869524)*n.l5 + (90932515985208)*n.h2 + (334168860346994)*n.h3 + (341377619188674)*n.h4 + (352007823057502)*n.h5) +
  n.l4*(-5308330358082496 + (8216094895416)*n.l4 + (34858863712438)*n.l5 + (589700856001070)*n.h2 + (1058767691587642)*n.h3 + (1076408985774438)*n.h4 + (1086294169525748)*n.h5) +
  n.l5*(-8797386042306348 + (42230494725642)*n.l5 + (900753335435142)*n.h2 + (1443776503346338)*n.h3 + (1439503103567676)*n.h4 + (1465865054990942)*n.h5) +
  n.h2*(-4708026060808316 + (257472424430196)*n.h2 + (1036682659462266)*n.h3 + (1401829276527672)*n.h4 + (1862846990746950)*n.h5) +
  n.h3*(-10514891495720964 + (1044610144195076)*n.h3 + (2612193326686634)*n.h4 + (3189417508874456)*n.h5) +
  n.h4*(-13422308540668700 + (1577529423780626)*n.h4 + (3707842948800740)*n.h5) +
  n.h5*(-16884989051550340 + (2118390653892680)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data3
