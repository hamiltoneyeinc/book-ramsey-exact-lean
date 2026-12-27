module
public import LeapsInBounds.Proofs.BookRamsey915.Bernstein
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.LogBounds
open Real

set_option maxHeartbeats 2000000

/-- An upper bound for 4096 log₂(a/d), with either sign of the exponent. -/
def ratio (a d z : ℤ) : Bool :=
  decide (0 < a ∧ 0 < d ∧ a^4096 * 2^(-z).toNat ≤ d^4096 * 2^z.toNat)

theorem ratio_sound {a d z : ℤ} (h : ratio a d z = true) :
    4096 * log ((a:ℝ)/d) ≤ z * log 2 := by
  simp only [ratio,decide_eq_true_eq] at h
  have ha : 0 < (a:ℝ) := by exact_mod_cast h.1
  have hd : 0 < (d:ℝ) := by exact_mod_cast h.2.1
  have e : (a:ℝ)^4096 * 2^(-z).toNat ≤ (d:ℝ)^4096 * 2^z.toNat := by
    exact_mod_cast h.2.2
  have b := log_le_log (by positivity) e
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at b
  rw [log_div ha.ne' hd.ne']
  have c : (z.toNat : ℝ) - ((-z).toNat : ℝ) = z := by
    exact_mod_cast Int.toNat_sub_toNat_neg z
  push_cast at b
  linarith only [b,congrArg (fun x : ℝ => x * log 2) c]

/-- Round a tangent correction outwards, including negative corrections. -/
def roundUp (x y : ℤ) : Bool :=
  decide (4096*x*10000000000 ≤ y*6931471803 ∧ 4096*x*10000000000 ≤ y*6931471808)

theorem round_sound {x y : ℤ} (h : roundUp x y = true) :
    4096*(x:ℝ) ≤ y * log 2 := by
  simp only [roundUp,decide_eq_true_eq] at h
  rcases le_total 0 (y:ℝ) with hy|hy
  · have a : 4096*(x:ℝ)*10000000000 ≤ y*6931471803 := by exact_mod_cast h.1
    linarith only [a,mul_le_mul_of_nonneg_left log_two_gt_d9.le hy]
  have a : 4096*(x:ℝ)*10000000000 ≤ y*6931471808 := by exact_mod_cast h.2
  linarith only [a,mul_le_mul_of_nonpos_left log_two_lt_d9.le hy]

/-- The polar form has determinant a*c-b² ≤ 0. The squared polar value
at the midpoint bounds the product of the two diagonal values. -/
private theorem tangent (q w p d : ℝ)
    (hq : 0 < q) (hw : 0 < w) (hp : 0 ≤ p) (hd : 0 < d)
    (det : w*q ≤ p^2) :
    log (q/d) ≤ log (w/(4*d)) + (4*p-2*w)/w := by
  have hp' : 0 < p := by
    by_contra! h
    rw [le_antisymm h hp] at det
    nlinarith only [det,mul_pos hw hq]
  have a := log_le_log (mul_pos hw hq) det
  rw [log_mul hw.ne' hq.ne',log_pow] at a
  have b := log_le_sub_one_of_pos (show 0 < 2*p/w by positivity)
  rw [log_div (by positivity) hw.ne',log_mul (by norm_num) hp'.ne'] at b
  rw [log_div hq.ne' hd.ne',log_div hw.ne' (by positivity),
    log_mul (by norm_num) hd.ne',show (4:ℝ) = 2^2 by norm_num,log_pow,
    show ((2:ℝ)^2*p-2*w)/w = 2*(2*p/w-1) by field_simp]
  push_cast at a ⊢
  linarith only [a,b]

noncomputable def quad (a b c : ℤ) (u v : ℝ) : ℝ :=
  a*u^2 + 2*b*u*v + c*v^2

def slope (a b c d z L R : ℤ) : Bool :=
  let w := a+2*b+c
  decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a*c ≤ b^2) &&
    ratio w (4*d) z && roundUp (2*(a-c)) ((L-z)*w) && roundUp (2*(c-a)) ((R-z)*w)

private theorem slope_sound {a b c d z L R : ℤ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (nz : quad a b c u v ≠ 0) (h : slope a b c d z L R = true) :
    4096 * log |quad a b c u v / d| ≤ (u*L + v*R) * log 2 := by
  let w := a+2*b+c
  let p := ((a:ℝ)+b)*u + ((b:ℝ)+c)*v
  simp only [slope,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb,hc,det⟩,base⟩,left⟩,right⟩ := h
  have mid := ratio_sound base
  have wr : 0 < w ∧ 0 < d := by
    simp only [ratio,decide_eq_true_eq] at base
    unfold w; omega
  have hw : 0 < (w:ℝ) := by exact_mod_cast wr.1
  have hd : 0 < (d:ℝ) := by exact_mod_cast wr.2
  have q : 0 < quad a b c u v := lt_of_le_of_ne (by unfold quad; positivity) (Ne.symm nz)
  have disc : (a:ℝ)*c ≤ (b:ℝ)^2 := by exact_mod_cast det
  have polar : (w:ℝ)*quad a b c u v ≤ p^2 := by
    unfold w quad p
    push_cast
    linarith only [mul_nonneg (sub_nonneg.mpr disc) (sq_nonneg (u-v))]
  have t := tangent _ _ _ _ q hw (by unfold p; positivity) hd polar
  have f : 4096 * ((4*p-2*w)/w) ≤ (u*L+v*R-z)*log 2 := by
    rw [← mul_div_assoc,div_le_iff₀ hw]
    have l := mul_le_mul_of_nonneg_left (round_sound left) hu
    have r := mul_le_mul_of_nonneg_left (round_sound right) hv
    have s := congrArg (fun x : ℝ => x*((z:ℝ)*log 2-4096*2)*(w:ℝ)) e
    unfold p w at *
    push_cast at l r s ⊢
    linarith only [l,r,s]
  rw [abs_of_pos (div_pos q hd)]
  change 4096 * log ((w:ℝ)/((4*d:ℤ):ℝ)) ≤ _ at mid
  rw [Int.cast_mul,Int.cast_ofNat] at mid
  linarith only [mid,t,f]

/-- A constant bound is also valid on intervals containing a zero. -/
def test (a b c d z L R : ℤ) : Bool :=
  (decide (z ≤ L ∧ z ≤ R) && ratio (max |a| (max |b| |c|)) d z) ||
    slope a b c d z L R || slope (-a) (-b) (-c) d z L R

theorem test_sound {a b c d z L R : ℤ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (e : u+v = 1) (nz : quad a b c u v ≠ 0) (h : test a b c d z L R = true) :
    4096 * log |quad a b c u v / d| ≤ (u*L + v*R) * log 2 := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (⟨⟨l,r⟩,base⟩|h)|h
  · let m := max |a| (max |b| |c|)
    have hd : 0 < (d:ℝ) := by
      simp only [ratio,decide_eq_true_eq] at base
      exact_mod_cast base.2.1
    have la : |(a:ℝ)| ≤ m := by exact_mod_cast (show |a| ≤ m from le_max_left _ _)
    have lb : |(b:ℝ)| ≤ m := by
      exact_mod_cast (show |b| ≤ m from (le_max_left _ _).trans (le_max_right _ _))
    have lc : |(c:ℝ)| ≤ m := by
      exact_mod_cast (show |c| ≤ m from (le_max_right _ _).trans (le_max_right _ _))
    have bound : |quad a b c u v| ≤ (m:ℝ) := by
      unfold quad
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      simp only [abs_mul,abs_pow,abs_of_nonneg hu,abs_of_nonneg hv,abs_of_pos (show (0:ℝ)<2 by norm_num)]
      calc
        _ ≤ (m:ℝ)*u^2 + 2*m*u*v + m*v^2 := by gcongr
        _ = (m:ℝ) := by linear_combination (m:ℝ)*(u+v+1)*e
    have zz : (z:ℝ) ≤ u*L+v*R := by
      have l' : (z:ℝ) ≤ L := by exact_mod_cast l
      have r' : (z:ℝ) ≤ R := by exact_mod_cast r
      linarith only [mul_le_mul_of_nonneg_left l' hu,mul_le_mul_of_nonneg_left r' hv,
        congrArg (fun x : ℝ => x*z) e]
    rw [abs_div,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (log_le_log (div_pos (abs_pos.mpr nz) hd)
      (div_le_div_of_nonneg_right bound hd.le)) (by norm_num : (0:ℝ) ≤ 4096)).trans
        ((ratio_sound base).trans (mul_le_mul_of_nonneg_right zz (log_pos (by norm_num)).le))
  · exact slope_sound hu hv e nz h
  have n : quad (-a) (-b) (-c) u v = -quad a b c u v := by
    unfold quad; push_cast; ring
  have v' := slope_sound hu hv e (by rw [n]; exact neg_ne_zero.mpr nz) h
  rwa [n,neg_div,abs_neg] at v'

end LeapsInBounds.Proofs.BookRamsey915.LogBounds
