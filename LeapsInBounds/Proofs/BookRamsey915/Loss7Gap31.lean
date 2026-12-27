module
public import LeapsInBounds.Proofs.BookRamsey915.SevenProfiles
public import LeapsInBounds.Proofs.BookRamsey915.Loss7Data31

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss7Data31
open BookGraph.Cert BookGraph.Cert.SevenProfiles Seven Columns Bernstein

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

-- The multiplicities of L₁, L₂, H₁ and F₂ follow from the three sizes
-- and total mass. Evaluate the remaining quadratic directly.
def gap (n : Counts) : ℤ :=
  36263606041787520577216 +
  n.c*(1390452069773492096 + (1729351696)*n.c + (-26014742810269544)*n.l3 + (280352405001624784)*n.l4 + (4371008157834115176)*n.l5 + (-26066214076453000)*n.h2 + (91066565031817520)*n.h3 + (-6095053464)*n.h4 + (-8126737952)*n.h5) +
  n.l3*(39613448916198917648 + (854718944)*n.l3 + (3848320432)*n.l4 + (-15608838549831968)*n.l5 + (-5584739372360341432)*n.h2 + (-5740806293080801248)*n.h3 + (-5558673157997018704)*n.h4 + (-5558673156526810848)*n.h5) +
  n.l4*(380215864261237034464 + (5205188560)*n.l4 + (-46826521864717248)*n.l5 + (-54860263597645746128)*n.h2 + (-54979216394000519696)*n.h3 + (-54706016682869892848)*n.h4 + (-54706016679024825488)*n.h5) +
  n.l5*(603828722610633638400 + (62435387647086048)*n.l5 + (-94797789794274475032)*n.h2 + (-96298533471723803584)*n.h3 + (-95650927841942953520)*n.h4 + (-95666536682001705584)*n.h5) +
  n.h2*(-5296153348479486272712 + (16105303632918014688)*n.h2 + (48205740608279036640)*n.h3 + (68748990849140139976)*n.h4 + (82186071437022963824)*n.h5) +
  n.h3*(-5409485235622383709728 + (32622432235022401728)*n.h3 + (89350212245558798592)*n.h4 + (100063886045366234368)*n.h5) +
  n.h4*(-577067756264660213920 + (61964738486479258416)*n.h4 + (118496653517094875520)*n.h5) +
  n.h5*(-1056679856012635190800 + (72390424878903433984)*n.h5)

theorem exactGap (n : Counts) (e : n.valid 0) :
    charge form.maxima (n.table 0) + offset form 22 = gap n := by
  have x := e
  unfold Counts.valid Counts.f2 at x
  have f : n.f3 = 0 := by omega
  have g : n.f4 = 0 := by omega
  norm_num [charge,total,Counts.table,form,maxima,pairCap,before,pair,vtx,offset,den6,
    Counts.l1,Counts.l2,Counts.f2,Counts.h1,gap,f,g]
  ring

end LeapsInBounds.Proofs.BookRamsey915.Loss7Data31
