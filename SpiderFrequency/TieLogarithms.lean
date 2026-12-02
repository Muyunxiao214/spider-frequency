module

public import SpiderFrequency.TieSpectralReduction
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieLogarithms

open TieIntervalCertificate TieSpectralReduction

noncomputable def unitLinearForm (μ u : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  Complex.log μ + (n : ℂ)*Complex.log u + ((2*j : ℤ) : ℂ)*Complex.log (-1)

/-- Reducing to the principal branch changes the logarithm by an even
integer multiple of the logarithm of minus one. -/
theorem principal_log_form (μ u : ℂ) (hμ : μ ≠ 0) (hu : u ≠ 0) (n : ℕ) :
    ∃ j : ℤ, |2*j| ≤ (n : ℤ)+2 ∧
      Complex.log (μ*u^n) = unitLinearForm μ u n j := by
  have he : Complex.exp (Complex.log μ + (n : ℂ)*Complex.log u) = μ*u^n := by
    rw [Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_log hμ, Complex.exp_log hu]
  obtain ⟨j, hj⟩ := Complex.log_exp_exists (Complex.log μ + (n : ℂ)*Complex.log u)
  rw [he] at hj
  have harg : (μ*u^n).arg = μ.arg + (n : ℝ)*u.arg + (2*(j : ℝ))*Real.pi := by
    have h := congrArg Complex.im hj
    simp only [Complex.log_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
      Complex.natCast_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, mul_one, add_zero] at h
    linear_combination h
  have hc : |2*(j : ℝ)| ≤ (n : ℝ)+2 := by
    apply le_of_mul_le_mul_right _ Real.pi_pos
    calc
      |2*(j : ℝ)| * Real.pi = |(μ*u^n).arg-(μ.arg+(n : ℝ)*u.arg)| := by
        rw [show (μ*u^n).arg-(μ.arg+(n : ℝ)*u.arg) = 2*(j : ℝ)*Real.pi by linarith]
        rw [abs_mul (2*(j : ℝ)) Real.pi, abs_of_pos Real.pi_pos]
      _ ≤ |(μ*u^n).arg| + |μ.arg+(n : ℝ)*u.arg| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (μ*u^n).arg 0 (μ.arg+(n : ℝ)*u.arg)
      _ ≤ Real.pi + (Real.pi + (n : ℝ)*Real.pi) := by
        apply add_le_add (Complex.abs_arg_le_pi _)
        apply (abs_add_le μ.arg ((n : ℝ)*u.arg)).trans
        have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
        rw [abs_mul (n : ℝ) u.arg, hnabs]
        exact add_le_add (Complex.abs_arg_le_pi _) (mul_le_mul_of_nonneg_left
          (Complex.abs_arg_le_pi _) (Nat.cast_nonneg n))
      _ = ((n : ℝ)+2)*Real.pi := by ring
  refine ⟨j, by exact_mod_cast hc, ?_⟩
  rw [hj, unitLinearForm, Complex.log_neg_one]
  push_cast
  ring

theorem log_norm_le_two_chord {z : ℂ} (hz : ‖z‖ = 1) : ‖Complex.log z‖ ≤ 2*‖z-1‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hl : Complex.log z = Complex.I*(z.arg : ℂ) := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hz, Complex.mul_re, Complex.mul_im]
  have he : Complex.exp (Complex.I*(z.arg : ℂ)) = z := by rw [← hl, Complex.exp_log hz0]
  have hc : ‖z-1‖ = 2*|Real.sin (z.arg/2)| := by
    calc
      _ = ‖Complex.exp (Complex.I*(z.arg : ℂ))-1‖ := by rw [he]
      _ = _ := by rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have hθ : |z.arg/2| ≤ Real.pi/2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin hθ
  rw [abs_div, abs_two] at hs
  have hpi : (1 : ℝ)/2 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  have hh := (mul_le_mul_of_nonneg_right hpi (show 0 ≤ |z.arg|/2 by positivity)).trans hs
  rw [hl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hc]
  linarith

private theorem log_residual_lower_of_form_lower {z : ℂ} (hz : ‖z‖ = 1)
    (hne : z-1 ≠ 0) {L : ℝ} (hL : L < Real.log ‖Complex.log z‖) :
    L-Real.log 2 < Real.log ‖z-1‖ := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hlog : Complex.log z ≠ 0 := by
    intro h
    have h' := Complex.exp_log hz0
    rw [h, Complex.exp_zero] at h'
    exact hne (sub_eq_zero.mpr h'.symm)
  have h := Real.log_le_log (norm_pos_iff.mpr hlog) (log_norm_le_two_chord hz)
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr hne)] at h
  linarith

/-- The two lower bounds for the actual three-term complex logarithmic forms. -/
def EffectiveFormBounds : Prop :=
  ∀ (a : ℝ), 7/4 < a → a < 9/5 → rootPoly a = 0 →
  ∀ n m : ℕ, 2 ≤ n → n < m →
    (∀ j : ℤ, |2*j| ≤ (n : ℤ)+2 → unitLinearForm (offset a) (rotation a) n j ≠ 0 →
      -(10^19*Real.log ((n : ℝ)+3)) <
        Real.log ‖unitLinearForm (offset a) (rotation a) n j‖) ∧
    (∀ j : ℤ, |2*j| ≤ (n : ℤ)+2 → unitLinearForm (gapOffset a (m-n)) (rotation a) n j ≠ 0 →
      -(10^19*((m-n : ℕ) : ℝ)*Real.log ((n : ℝ)+3)) <
        Real.log ‖unitLinearForm (gapOffset a (m-n)) (rotation a) n j‖)

private theorem apply_form_bound {μ u : ℂ} {n : ℕ} {L : ℝ}
    (hμ : ‖μ‖ = 1) (hu : ‖u‖ = 1) (hne : μ*u^n-1 ≠ 0)
    (H : ∀ j : ℤ, |2*j| ≤ (n : ℤ)+2 → unitLinearForm μ u n j ≠ 0 →
      L < Real.log ‖unitLinearForm μ u n j‖) :
    L-Real.log 2 < Real.log ‖μ*u^n-1‖ := by
  have unit_ne_zero {z : ℂ} (h : ‖z‖ = 1) : z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have hz : ‖μ*u^n‖ = 1 := by rw [norm_mul, norm_pow, hμ, hu, one_pow, one_mul]
  obtain ⟨j, hj, hl⟩ := principal_log_form μ u (unit_ne_zero hμ) (unit_ne_zero hu) n
  have hf : unitLinearForm μ u n j ≠ 0 := by
    intro he
    rw [← hl] at he
    have hexp := Complex.exp_log (unit_ne_zero hz)
    rw [he, Complex.exp_zero] at hexp
    exact hne (sub_eq_zero.mpr hexp.symm)
  apply log_residual_lower_of_form_lower hz hne
  rw [hl]
  exact H j hj hf

theorem effectiveLogBounds_of_form_bounds (H : EffectiveFormBounds) : EffectiveLogBounds := by
  intro a ha hb hr n m hn hm hne hne'
  obtain ⟨h₁, h₂⟩ := H a ha hb hr n m hn hm
  have hu := rotation_norm ha hb
  exact ⟨apply_form_bound (offset_norm ha hb) hu hne h₁,
    apply_form_bound (gap_offset_norm ha hb (m-n) (by omega)) hu hne' h₂⟩

end SpiderFrequency.TieLogarithms