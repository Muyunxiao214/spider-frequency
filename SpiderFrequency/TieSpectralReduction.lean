module

public import SpiderFrequency.TieIntervalCertificate
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieSpectralReduction

open TieResidues TieIntervalCertificate TieAnalyticReduction

def rootEquation (z : ℂ) : Prop := z^3 = 2*z^2-z+1

theorem alpha_root {a : ℝ} (hr : rootPoly a = 0) : rootEquation (a : ℂ) := by
  unfold rootPoly at hr
  unfold rootEquation
  exact_mod_cast (show a^3 = 2*a^2-a+1 by linear_combination hr)

theorem beta_quadratic {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    (beta a)^2 - (2-(a : ℂ))*beta a + (a⁻¹ : ℝ) = 0 := by
  have hRe : (beta a).re = betaRe a := rfl
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul,
      Complex.zero_re, hRe]
    have hs := beta_im_sq ha hu
    unfold betaRe at *
    linear_combination -hs
  · simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero,
      Complex.zero_im, hRe]
    unfold betaRe
    ring

theorem beta_root {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0) :
    rootEquation (beta a) := by
  have hne : a ≠ 0 := by linarith
  have hi : a⁻¹ = (a-1)^2 := by
    rw [← one_div]
    apply (div_eq_iff hne).2
    unfold rootPoly at hr
    linarith
  have hq := beta_quadratic ha hu
  have hiC : ((a⁻¹ : ℝ) : ℂ) = ((a : ℂ)-1)^2 := by exact_mod_cast hi
  rw [hiC] at hq
  have hA := alpha_root hr
  unfold rootEquation at *
  linear_combination (beta a-(a : ℂ))*hq + hA

theorem gamma_root {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0) :
    rootEquation (star (beta a)) := by
  simpa [rootEquation, star_pow, star_sub, star_add, star_mul, mul_comm] using
    congrArg star (beta_root ha hu hr)

private def evaluate (t : ℂ) (s : ℤ × ℤ × ℤ) : ℂ :=
  ((s.1 : ℂ)-(s.2.2 : ℂ)) + ((s.2.2 : ℂ)-(s.2.1 : ℂ))*t + (s.2.1 : ℂ)*t^2

private theorem evaluate_path {t : ℂ} (ht : rootEquation t) (n : ℕ) :
    evaluate t (integralPath n) = t^n := by
  unfold rootEquation at ht
  induction n with
  | zero => norm_num [evaluate, integralPath]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [integralPath, evaluate, Int.cast_add]
    linear_combination -((integralPath n).2.1 : ℂ)*ht

private def spectralDet (r s t xr xs xt yr ys yt : ℂ) : ℂ :=
  kappa t*(yr*xs-xr*ys) - kappa s*(yr*xt-xr*yt) - kappa r*(xs*yt-ys*xt)

private theorem evaluation_det (r s t : ℂ) (v w : ℤ × ℤ × ℤ) :
    2 * spectralDet r s t (evaluate r v) (evaluate s v) (evaluate t v)
      (evaluate r w) (evaluate s w) (evaluate t w) =
      (det (projection v) (projection w) : ℂ) * (s-r)*(t-r)*(t-s) := by
  simp only [spectralDet, kappa, evaluate, det, projection, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]
  ring

private theorem spectral_zero {r s t : ℂ} (hr : rootEquation r) (hs : rootEquation s)
    (ht : rootEquation t) {n m : ℕ} (hd : delta n m = 0) :
    spectralDet r s t (r^n) (s^n) (t^n) (r^m) (s^m) (t^m) = 0 := by
  have h := evaluation_det r s t (integralPath n) (integralPath m)
  rw [evaluate_path hr, evaluate_path hs, evaluate_path ht,
    evaluate_path hr, evaluate_path hs, evaluate_path ht] at h
  change 2 * _ = (delta n m : ℂ) * (s-r)*(t-r)*(t-s) at h
  simp only [hd, Int.cast_zero, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private theorem kappa_beta_ne_zero {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    kappa (beta a) ≠ 0 := by
  exact norm_ne_zero_iff.mp (by linarith [kappa_beta_norm_gt_one ha hu])

private theorem kappa_alpha_norm_lt {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    ‖kappa (a : ℂ)‖ < 23 := by
  have hp : 0 ≤ a := by linarith
  have hA := Complex.norm_of_nonneg hp
  unfold kappa
  calc
    ‖-7 + 6*(a : ℂ) - (a : ℂ)*(a : ℂ)‖
      ≤ (‖(-7 : ℂ)‖ + ‖6*(a : ℂ)‖) + ‖(a : ℂ)*(a : ℂ)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = 7 + 6*a + a*a := by
      rw [norm_neg, norm_mul, norm_mul, hA]
      rw [show ‖(7 : ℂ)‖ = (7 : ℝ) from Complex.norm_natCast 7,
        show ‖(6 : ℂ)‖ = (6 : ℝ) from Complex.norm_natCast 6]
    _ < 23 := by nlinarith [mul_pos (show 0 < (2-a) from by linarith) (show 0 < 2+a from by linarith)]

private theorem normalized_det {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    {n m : ℕ} (hnm : n ≤ m) (hd : delta n m = 0) :
    offset a * (rotation a)^n * (1-(ratio a)^(m-n)) - star (1-(ratio a)^(m-n)) =
      (kappa (a : ℂ) / kappa (beta a)) *
        ((rotation a)^n * (star (ratio a))^m - (ratio a)^m) := by
  let A : ℂ := (a : ℂ)
  let B := beta a
  let C := star B
  have hA0 : A ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hB0 : B ≠ 0 := beta_ne_zero ha hu
  have hC0 : C ≠ 0 := star_ne_zero.mpr hB0
  have hK : kappa B ≠ 0 := kappa_beta_ne_zero ha hu
  have hz := spectral_zero (alpha_root hr) (beta_root ha hu hr) (gamma_root ha hu hr) hd
  change spectralDet A B C (A^n) (B^n) (C^n) (A^m) (B^m) (C^m) = 0 at hz
  unfold spectralDet at hz
  have hc : star A = A := Complex.conj_ofReal _
  change kappa C / kappa B * (B/C)^n * (1-(B/A)^(m-n)) - star (1-(B/A)^(m-n)) =
    (kappa A / kappa B) * ((B/C)^n * (star (B/A))^m - (B/A)^m)
  simp only [star_sub, star_pow, star_div₀, star_one, hc, show star B = C from rfl, div_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_sub_cancel_left]
  simp only [pow_add] at hz ⊢
  field_simp [hA0, hC0, hK]
  linear_combination hz

theorem determinant_error_bounds {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    {n m : ℕ} (hnm : n < m) (hd : delta n m = 0) :
    ‖offset a * (rotation a)^n-1‖ ≤ 48*(4/7 : ℝ)^(m-n) ∧
      ‖gapOffset a (m-n) * (rotation a)^n-1‖ ≤ 120*(4/7 : ℝ)^m := by
  let d := m-n
  let u := rotation a
  let x := offset a*u^n
  let v := (ratio a)^d
  let w : ℂ := star (1-v)
  let e := x*(1-v)-w
  have hu' : ‖u^n‖ = 1 := by simp [u, norm_pow, rotation_norm ha hu]
  have hx : ‖x‖ = 1 := by simp only [x, norm_mul, offset_norm ha hu, hu', mul_one]
  have hv (k : ℕ) : ‖(ratio a)^k‖ ≤ (4/7 : ℝ)^k := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ratio_norm_lt ha hu).le _
  have hvstar (k : ℕ) : ‖(star (ratio a))^k‖ = ‖(ratio a)^k‖ := by
    rw [← star_pow]
    exact Complex.norm_conj _
  have hk : ‖kappa (a : ℂ) / kappa (beta a)‖ ≤ 23 := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith [kappa_beta_norm_gt_one ha hu])).2
      (by linarith [kappa_alpha_norm_lt ha hu, kappa_beta_norm_gt_one ha hu])
  have hrs : ‖u^n*(star (ratio a))^m-(ratio a)^m‖ ≤ 2*(4/7 : ℝ)^m := by
    calc
      _ ≤ ‖u^n*(star (ratio a))^m‖+‖(ratio a)^m‖ := norm_sub_le _ _
      _ = 2*‖(ratio a)^m‖ := by rw [norm_mul, hu', one_mul, hvstar]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv m) (by norm_num)
  have hE : ‖e‖ ≤ 46*(4/7 : ℝ)^m := by
    have he : e = _ := normalized_det ha hu hr hnm.le hd
    rw [he, norm_mul]
    have h := mul_le_mul hk hrs (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 23)
    convert h using 1
    ring
  have hD : 0 < d := by dsimp [d]; omega
  have hw : (3 : ℝ)/7 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at h
    have hhPow := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 4/7 from by norm_num)
      (by norm_num) (show 1 ≤ d from by omega)
    have hh : ‖v‖ ≤ (4 : ℝ)/7 := (hv d).trans (by simpa only [pow_one] using hhPow)
    rw [show ‖w‖ = ‖1-v‖ from Complex.norm_conj _]
    linarith
  have hp : (4/7 : ℝ)^m ≤ (4/7 : ℝ)^d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [d]; omega)
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  constructor
  · change ‖x-1‖ ≤ 48*(4/7 : ℝ)^d
    have he : x-1 = e + x*v-star v := by simp only [e, w, star_sub, star_one]; ring
    calc
      _ ≤ ‖e+x*v‖+‖star v‖ := he ▸ norm_sub_le _ _
      _ ≤ ‖e‖+‖x*v‖+‖star v‖ := add_le_add_left (norm_add_le _ _) _
      _ = ‖e‖+‖v‖+‖v‖ := by rw [norm_mul, hx, one_mul, show ‖star v‖ = ‖v‖ from Complex.norm_conj _]
      _ ≤ _ := by linarith [hv d]
  · change ‖gapOffset a d*u^n-1‖ ≤ 120*(4/7 : ℝ)^m
    have he : gapOffset a d*u^n-1 = e/w := by
      change offset a*((1-v)/w)*u^n-1 = (offset a*u^n*(1-v)-w)/w
      field_simp [hwne]
    rw [he, norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖w‖)).2
    have hprod := mul_le_mul_of_nonneg_left hw (show 0 ≤ 120*(4/7 : ℝ)^m from by positivity)
    linarith [show 0 ≤ (4/7 : ℝ)^m from by positivity]

private theorem log_residual_bound (x c L : ℝ) (e k : ℕ) (hc : 0 < c) (hx : 0 < x)
    (hc' : Real.log c + Real.log 2 ≤ 120) (hk : 1 ≤ k) (hL : (4 : ℝ)/5 ≤ L)
    (hu : x ≤ c*(4/7 : ℝ)^e)
    (hl : -(10^19*(k : ℝ)*L)-Real.log 2 < Real.log x) :
    (e : ℝ) < 3*10^19*(k : ℝ)*L := by
  have ht := Real.log_le_log hx hu
  rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at ht
  have hp := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4/7)
  have hp' := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ e from by positivity)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod : (4 : ℝ)/5 ≤ (k : ℝ)*L := by
    exact hL.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hkR (by linarith : 0 ≤ L))
  linarith

/-- Arithmetic after the two logarithmic lower bounds. -/
theorem index_cap_of_log_residuals {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (hr : rootPoly a = 0) {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hd : delta n m = 0)
    (hfirstPos : 0 < ‖offset a * (rotation a)^n-1‖)
    (hsecondPos : 0 < ‖gapOffset a (m-n) * (rotation a)^n-1‖)
    (hfirst : -(10^19*Real.log ((n : ℝ)+3))-Real.log 2 < Real.log ‖offset a * (rotation a)^n-1‖)
    (hsecond : -(10^19*((m-n : ℕ) : ℝ)*Real.log ((n : ℝ)+3))-Real.log 2 <
      Real.log ‖gapOffset a (m-n) * (rotation a)^n-1‖) :
    n < 10^45 := by
  let L := Real.log ((n : ℝ)+3)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : (4 : ℝ)/5 ≤ L := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1/5)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h
    have he := Real.log_le_log (by norm_num : (0 : ℝ) < 5) (show (5 : ℝ) ≤ (n : ℝ)+3 from by linarith)
    dsimp [L]
    linarith
  have logConst (c : ℝ) (hc : 0 < c) (ht : c ≤ 120) : Real.log c + Real.log 2 ≤ 120 := by
    have h := Real.log_le_sub_one_of_pos hc
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  obtain ⟨he, he'⟩ := determinant_error_bounds ha hu hr hnm hd
  have hD : ((m-n : ℕ) : ℝ) < 3*10^19*L := by
    simpa only [Nat.cast_one, mul_one] using log_residual_bound _ 48 L (m-n) 1 (by norm_num)
      hfirstPos (logConst 48 (by norm_num) (by norm_num)) (by omega) hL he (by simpa using hfirst)
  have hM : (m : ℝ) < 3*10^19*((m-n : ℕ) : ℝ)*L :=
    log_residual_bound _ 120 L m (m-n) (by norm_num) hsecondPos
      (logConst 120 (by norm_num) (by norm_num)) (by omega) hL he' hsecond
  have hb := mul_lt_mul_of_pos_left hD (show 0 < (3*10^19 : ℝ)*L from by linarith)
  have hbig : (n : ℝ) < 9*10^38*(Real.log ((n : ℝ)+3))^2 := by
    have hnmR : (n : ℝ) < m := by exact_mod_cast hnm
    dsimp [L] at hb hM
    nlinarith only [hnmR, hM, hb]
  exact_mod_cast index_cap_real (n : ℝ) hnR hbig

open Polynomial in
private theorem no_rational_root {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    (q : ℚ) : (q : ℝ) ≠ a := by
  let p : ℤ[X] := X*(X-C 1)^2-C 1
  have hp0 : (X*(X-C (1 : ℤ))^2 : ℤ[X]).Monic :=
    monic_X.mul ((monic_X_sub_C 1).pow 2)
  have hdeg : (C (1 : ℤ)).degree < (X*(X-C (1 : ℤ))^2 : ℤ[X]).degree := by
    rw [degree_C (by decide : (1 : ℤ) ≠ 0), degree_eq_natDegree hp0.ne_zero,
      monic_X.natDegree_mul ((monic_X_sub_C 1).pow 2), natDegree_X,
      (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]
    decide
  have hp : p.Monic := hp0.sub_of_left hdeg
  have hi : IsIntegral ℤ a := ⟨p, hp, by
    change eval₂ (algebraMap ℤ ℝ) a p = 0
    simpa only [p, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, map_one, rootPoly] using hr⟩
  intro h
  obtain ⟨z, hz⟩ := hi.mem_range_ratCast_iff.mp ⟨q, h⟩
  have hc1 : (1 : ℤ) < z := by exact_mod_cast (show (1 : ℝ) < (z : ℝ) from by linarith)
  have hc2 : z < (2 : ℤ) := by exact_mod_cast (show (z : ℝ) < (2 : ℝ) from by linarith)
  omega

theorem beta_star_add (a : ℝ) : beta a + star (beta a) = 2-(a : ℂ) := by
  apply Complex.ext
  · have hre : (beta a).re = betaRe a := rfl
    have hc : (star (beta a)).re = (beta a).re := Complex.conj_re _
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re, hc, hre]
    unfold betaRe
    ring
  · simp

private theorem beta_star_mul {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    beta a * star (beta a) = ((a⁻¹ : ℝ) : ℂ) := by
  calc
    _ = ((‖beta a‖ : ℝ) : ℂ)^2 := Complex.mul_conj' _
    _ = _ := by rw [← Complex.ofReal_pow, beta_norm_sq ha hu]

private theorem beta_ne_star {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) :
    beta a ≠ star (beta a) := by
  intro he
  have he' := congrArg Complex.im he
  rw [show (star (beta a)).im = -(beta a).im from Complex.conj_im _] at he'
  have hi : (1 : ℝ)/2 < a⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ (by linarith : 0 < a)).2 (by linarith)
  have hbr : 0 ≤ betaRe a ∧ betaRe a ≤ 1/4 := by unfold betaRe; constructor <;> linarith
  have hb := pow_le_pow_left₀ hbr.1 hbr.2 2
  have him : (beta a).im = 0 := by linarith
  have hs := beta_im_sq ha hu
  rw [him] at hs
  nlinarith only [hs, hi, hb]

private theorem evaluate_constant {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    (v : ℤ × ℤ × ℤ) (h : evaluate (beta a) v = evaluate (star (beta a)) v) :
    ∀ t : ℂ, evaluate t v = (v.1 : ℂ) := by
  have hfactor : evaluate (beta a) v - evaluate (star (beta a)) v =
      (beta a-star (beta a)) * ((v.2.2 : ℂ)-(v.2.1 : ℂ)+(v.2.1 : ℂ)*(beta a+star (beta a))) := by
    unfold evaluate
    ring
  rw [h, sub_self, beta_star_add] at hfactor
  have hcoeff := (mul_eq_zero.mp hfactor.symm).resolve_left (sub_ne_zero.mpr (beta_ne_star ha hu))
  have hreal : (v.2.2 : ℝ)-(v.2.1 : ℝ)+(v.2.1 : ℝ)*(2-a) = 0 := by
    exact_mod_cast hcoeff
  have hy : v.2.1 = 0 := by
    by_contra hn
    have hnR : (v.2.1 : ℝ) ≠ 0 := by exact_mod_cast hn
    apply no_rational_root ha hu hr (2+((v.2.2 : ℚ)-(v.2.1 : ℚ))/(v.2.1 : ℚ))
    push_cast
    field_simp [hnR]
    linear_combination hreal
  have hz : v.2.2 = 0 := by
    have hb : (v.2.2 : ℝ) = 0 := by simpa [hy] using hreal
    exact_mod_cast hb
  intro t
  simp [evaluate, hy, hz]

theorem rotation_pow_ne_one {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5) (hr : rootPoly a = 0)
    {d : ℕ} (hd : 0 < d) : (rotation a)^d ≠ 1 := by
  intro he
  have hB := beta_ne_zero ha hu
  have hC : star (beta a) ≠ 0 := star_ne_zero.mpr hB
  have hpow : (beta a)^d = (star (beta a))^d := by
    unfold rotation at he
    rw [div_pow] at he
    exact (div_eq_one_iff_eq (pow_ne_zero _ hC)).mp he
  have h := evaluate_constant ha hu hr (integralPath d) (by
    rw [evaluate_path (beta_root ha hu hr), evaluate_path (gamma_root ha hu hr), hpow])
  have heq := (h (a : ℂ)).trans (h (beta a)).symm
  rw [evaluate_path (alpha_root hr), evaluate_path (beta_root ha hu hr)] at heq
  have heq' := congrArg norm heq
  rw [norm_pow, norm_pow, Complex.norm_of_nonneg (by linarith : 0 ≤ a)] at heq'
  have hi : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hb : ‖beta a‖ < 1 := by nlinarith [beta_norm_sq ha hu, norm_nonneg (beta a)]
  have hab : ‖beta a‖ < a := hb.trans (by linarith)
  exact (pow_lt_pow_left₀ hab (norm_nonneg _) hd.ne').ne heq'.symm

private def inverseKappaNumerator (t : ℂ) : ℂ := 8-7*t+18*t^2

private theorem kappa_inverse {t : ℂ} (ht : rootEquation t) :
    kappa t * inverseKappaNumerator t = 23 := by
  unfold kappa inverseKappaNumerator rootEquation at *
  linear_combination (79-18*t)*ht

private theorem kappa_norm_product {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (hr : rootPoly a = 0) :
    kappa (a : ℂ) * kappa (beta a) * kappa (star (beta a)) = 23 := by
  let B := beta a
  let C := star B
  let s := B+C
  let p := B*C
  have hsp : kappa (a : ℂ)*kappa B*kappa C =
      kappa (a : ℂ)*(49-42*s+7*s^2+22*p-6*p*s+p^2) := by
    unfold s p kappa
    ring
  have hs : s = 2-(a : ℂ) := beta_star_add a
  have hne : a ≠ 0 := by linarith
  have hi : a⁻¹ = (a-1)^2 := by
    rw [← one_div]
    apply (div_eq_iff hne).2
    unfold rootPoly at hr
    linarith
  have hp : p = ((a : ℂ)-1)^2 := (beta_star_mul ha hu).trans (by exact_mod_cast hi)
  rw [hsp, hs, hp]
  have h := alpha_root hr
  unfold rootEquation kappa at *
  linear_combination (-(a : ℂ)^3+2*(a : ℂ)^2-(a : ℂ)+51)*h

private def inverseKappaPath (n : ℕ) : ℤ × ℤ × ℤ :=
  let v := integralPath n
  let w := integralPath (n+1)
  let p := integralPath (n+2)
  (8*v.1-7*w.1+18*p.1, 8*v.2.1-7*w.2.1+18*p.2.1, 8*v.2.2-7*w.2.2+18*p.2.2)

private theorem evaluate_inverseKappaPath {t : ℂ} (ht : rootEquation t) (n : ℕ) :
    evaluate t (inverseKappaPath n) = t^n * inverseKappaNumerator t := by
  have h : evaluate t (inverseKappaPath n) = 8*evaluate t (integralPath n) -
        7*evaluate t (integralPath (n+1)) + 18*evaluate t (integralPath (n+2)) := by
    simp [evaluate, inverseKappaPath]
    ring
  rw [h, evaluate_path ht, evaluate_path ht, evaluate_path ht, pow_add, pow_add]
  unfold inverseKappaNumerator
  ring

theorem offset_residual_ne_zero {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (hr : rootPoly a = 0) (n : ℕ) : offset a * (rotation a)^n-1 ≠ 0 := by
  intro h
  let A : ℂ := (a : ℂ)
  let B := beta a
  let C := star B
  have hA := alpha_root hr
  have hB := beta_root ha hu hr
  have hC := gamma_root ha hu hr
  have hC0 : C ≠ 0 := star_ne_zero.mpr (beta_ne_zero ha hu)
  have hKB : kappa B ≠ 0 := kappa_beta_ne_zero ha hu
  have hKC : kappa C ≠ 0 := by rw [show C = star B by rfl, kappa_star]; exact star_ne_zero.mpr hKB
  have hcross : kappa C * B^n = kappa B * C^n := by
    have he := sub_eq_zero.mp h
    change kappa C/kappa B * (B/C)^n = 1 at he
    rw [div_pow, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hKB (pow_ne_zero _ hC0))] at he
    exact he
  have hc (r : ℂ) (hroot : rootEquation r) (hr0 : kappa r ≠ 0) :
      inverseKappaNumerator r = 23/kappa r :=
    (eq_div_iff hr0).2 (by simpa only [mul_comm] using kappa_inverse hroot)
  have hEq : B^n*inverseKappaNumerator B = C^n*inverseKappaNumerator C := by
    rw [hc B hB hKB, hc C hC hKC]
    field_simp [hKB, hKC]
    linear_combination hcross
  let v := inverseKappaPath n
  have hconst := evaluate_constant ha hu hr v (by
    unfold v
    rw [evaluate_inverseKappaPath hB, evaluate_inverseKappaPath hC]
    exact hEq)
  have hval (r : ℂ) (ht : rootEquation r) :
      kappa r * (v.1 : ℂ) = 23*r^n := by
    rw [← hconst r, show v = inverseKappaPath n from rfl, evaluate_inverseKappaPath ht]
    rw [show kappa r * (r^n * inverseKappaNumerator r) =
      (kappa r * inverseKappaNumerator r)*r^n by ring, kappa_inverse ht]
  have hP : A*B*C = 1 := by
    rw [mul_assoc, show B*C = ((a⁻¹ : ℝ) : ℂ) from beta_star_mul ha hu]
    have hne : a ≠ 0 := by linarith
    change (a : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1
    exact_mod_cast mul_inv_cancel₀ hne
  have hP' : kappa A*kappa B*kappa C = 23 := kappa_norm_product ha hu hr
  have hpow : ((v.1 : ℂ))^3 = 529 := by
    have h1 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (hval A hA) (hval B hB)) (hval C hC)
    have hl : kappa A * (v.1 : ℂ) * (kappa B * (v.1 : ℂ)) * (kappa C * (v.1 : ℂ)) =
        (kappa A*kappa B*kappa C)*(v.1 : ℂ)^3 := by ring
    have hR : (23*A^n)*(23*B^n)*(23*C^n) = 23^3*(A*B*C)^n := by
      rw [mul_pow, mul_pow]
      ring
    rw [hl, hR, hP', hP, one_pow] at h1
    linear_combination (1/23 : ℂ)*h1
  have hpow' : v.1^3 = (529 : ℤ) := by exact_mod_cast hpow
  have hlo : (8 : ℤ) < v.1 := by
    by_contra! hh
    have hk := (show Odd (3 : ℕ) from ⟨1, by decide⟩).pow_le_pow.mpr hh
    norm_num at hk
    omega
  have hhi : v.1 < (9 : ℤ) := by
    by_contra! hh
    have hk := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 9) hh 3
    norm_num at hk
    omega
  omega

theorem gap_residual_ne_zero {a : ℝ} (ha : 7/4 < a) (hu : a < 9/5)
    (hr : rootPoly a = 0) {n m : ℕ} (hnm : n < m) (hd : delta n m = 0) :
    gapOffset a (m-n) * (rotation a)^n-1 ≠ 0 := by
  intro hz
  let u := rotation a
  let v := ratio a
  let h := 1-v^(m-n)
  have hg : h ≠ 0 := gap_base_ne_zero ha hu (by omega)
  have hg' : star h ≠ 0 := star_ne_zero.mpr hg
  have he := sub_eq_zero.mp hz
  change offset a * (h/star h) * u^n = 1 at he
  have he' : offset a*u^n*h = star h := by
    field_simp [hg'] at he
    simpa only [mul_assoc, mul_comm h (u^n)] using he
  have hk0 : kappa (a : ℂ) ≠ 0 := by
    intro hk
    have hp := kappa_norm_product ha hu hr
    rw [hk, zero_mul, zero_mul] at hp
    norm_num at hp
  have hv0 : star v ≠ 0 := star_ne_zero.mpr (div_ne_zero (beta_ne_zero ha hu)
    (Complex.ofReal_ne_zero.mpr (by linarith)))
  have heq := normalized_det ha hu hr hnm.le hd
  change offset a*u^n*h-star h = (kappa (a : ℂ)/kappa (beta a))*(u^n*(star v)^m-v^m) at heq
  rw [he', sub_self] at heq
  have hcancel := (mul_eq_zero.mp heq.symm).resolve_left (div_ne_zero hk0 (kappa_beta_ne_zero ha hu))
  have hsv : star v = star (beta a) / (a : ℂ) := by
    change star (beta a / (a : ℂ)) = _
    rw [star_div₀, show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal _]
  have hprod : u*star v = v := by
    rw [hsv]
    change beta a/star (beta a)*(star (beta a)/(a : ℂ)) = beta a/(a : ℂ)
    field_simp [star_ne_zero.mpr (beta_ne_zero ha hu), Complex.ofReal_ne_zero.mpr (by linarith : a ≠ 0)]
    exact mul_div_cancel_right₀ _ (star_ne_zero.mpr (beta_ne_zero ha hu))
  rw [show v^m = u^m*(star v)^m by rw [← mul_pow, hprod], ← sub_mul] at hcancel
  have hpow := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right (pow_ne_zero m hv0))
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [rotation_norm ha hu]; norm_num)
  have hm : m = n+(m-n) := by omega
  have hpow' : u^n = u^n*u^(m-n) := hpow.trans (by conv_lhs => rw [hm, pow_add])
  have he1 : (1 : ℂ) = u^(m-n) := mul_left_cancel₀ (pow_ne_zero n hu0) (by simpa using hpow')
  exact rotation_pow_ne_one ha hu hr (by omega : 0 < m-n) he1.symm

/-- The two specialized effective lower bounds required from logarithmic forms.
The spectral reduction supplies the nonvanishing premises before invoking them. -/
def EffectiveLogBounds : Prop :=
  ∀ (a : ℝ), 7/4 < a → a < 9/5 → rootPoly a = 0 →
  ∀ n m : ℕ, 2 ≤ n → n < m →
    offset a * (rotation a)^n-1 ≠ 0 →
    gapOffset a (m-n) * (rotation a)^n-1 ≠ 0 →
    (-(10^19*Real.log ((n : ℝ)+3))-Real.log 2 < Real.log ‖offset a * (rotation a)^n-1‖) ∧
    (-(10^19*((m-n : ℕ) : ℝ)*Real.log ((n : ℝ)+3))-Real.log 2 <
      Real.log ‖gapOffset a (m-n) * (rotation a)^n-1‖)

theorem no_distinct_tie_of_effective_log_bounds (hlog : EffectiveLogBounds)
    (n m : ℕ) (hn : 2 ≤ n) (hm : n < m) : delta n m ≠ 0 := by
  apply no_distinct_tie_of_concrete_estimates _ n m hn hm
  intro a ha hu hr i j hi hij he
  have hfirst := offset_residual_ne_zero ha hu hr i
  have hsecond := gap_residual_ne_zero ha hu hr hij he
  obtain ⟨hl, hl'⟩ := hlog a ha hu hr i j hi hij hfirst hsecond
  exact ⟨index_cap_of_log_residuals ha hu hr hi hij he (norm_pos_iff.mpr hfirst)
    (norm_pos_iff.mpr hsecond) hl hl', determinant_error_bounds ha hu hr hij he⟩

open Semantics in
theorem no_graph_tie_of_effective_log_bounds (hlog : EffectiveLogBounds)
    (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    ¬ (isHighest (spider L) p ∧ isHighest (spider L) q) :=
  no_graph_tie_of_determinants (no_distinct_tie_of_effective_log_bounds hlog) b c hb hbc

end SpiderFrequency.TieSpectralReduction
