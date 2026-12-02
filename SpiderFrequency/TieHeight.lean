module

public import SpiderFrequency.TieNumberField
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieHeight

open Height NumberField Polynomial
open scoped Real

noncomputable def normalizedLogHeight {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  logHeight₁ x / (Module.finrank ℚ K : ℝ)

private theorem degree_pos (K : Type*) [Field K] [NumberField K] :
    0 < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

private theorem of_integral_bound {K : Type*} [Field K] [NumberField K] {x : K} {B : ℝ} (hB : 1 ≤ B)
    (hI : IsIntegral ℤ x) (hEmb : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    normalizedLogHeight x ≤ Real.log B := by
  let y : 𝓞 K := ⟨x, hI⟩
  have hFinite (v : FinitePlace K) : log⁺ (v x) = 0 := by
    have h' : v x ≤ 1 := v.norm_embedding_eq x ▸ NumberField.FinitePlace.norm_le_one K v.maximalIdeal y
    exact (Real.posLog_eq_zero_iff _).2 (by simpa only [abs_of_nonneg (apply_nonneg v x)] using h')
  have hArch (v : InfinitePlace K) : log⁺ (v x) ≤ Real.log B := by
    have he : v x ≤ B := v.norm_embedding_eq x ▸ hEmb v.embedding
    rw [Real.posLog_eq_log_max_one (apply_nonneg v x)]
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hB he)
  unfold normalizedLogHeight
  apply (div_le_iff₀ (degree_pos K)).2
  rw [NumberField.logHeight₁_eq, show (∑ᶠ v : FinitePlace K, log⁺ (v x)) = 0 by simp [hFinite], add_zero]
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ)*Real.log B :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hArch v) (Nat.cast_nonneg _)
    _ = Real.log B * (Module.finrank ℚ K : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_comm]

private theorem integral_of_cubic {K : Type*} [Field K] {x : K}
    (h : x^3 = 2*x^2-x+1) : IsIntegral ℤ x := by
  let p : ℤ[X] := X*(X-C 1)^2-C 1
  have hp0 : (X*(X-C (1 : ℤ))^2 : ℤ[X]).Monic := monic_X.mul ((monic_X_sub_C 1).pow 2)
  have hd : (C (1 : ℤ)).degree < (X*(X-C (1 : ℤ))^2 : ℤ[X]).degree := by
    rw [degree_C one_ne_zero, degree_eq_natDegree hp0.ne_zero,
      monic_X.natDegree_mul ((monic_X_sub_C 1).pow 2), natDegree_X,
      (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]
    decide
  refine ⟨p, hp0.sub_of_left hd, ?_⟩
  simp only [p, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, map_one]
  linear_combination h

private theorem norm_of_cubic {z : ℂ} (h : z^3 = 2*z^2-z+1) : ‖z‖ < 2 := by
  have he : z*(z-1)^2 = 1 := by linear_combination h
  have hN := congrArg norm he
  rw [norm_mul, norm_pow, norm_one] at hN
  by_contra! hbad
  have hz := norm_sub_norm_le z (1 : ℂ)
  rw [norm_one] at hz
  have hsq : (1 : ℝ) ≤ ‖z-1‖^2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num)
      (show 1 ≤ ‖z-1‖ by linarith) 2
  have hprod := mul_le_mul hbad hsq (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg z)
  linarith

/-- Bounds for a root and for its evaluation in the kernel polynomial. -/
theorem cubic_height_bounds {K : Type*} [Field K] [NumberField K] {x : K}
    (hx : x^3 = 2*x^2-x+1) :
    normalizedLogHeight x ≤ 1 ∧ normalizedLogHeight (-7+6*x-x*x) ≤ 4 := by
  have hI := integral_of_cubic hx
  have hmap (σ : K →+* ℂ) : (σ x)^3 = 2*(σ x)^2-σ x+1 := by
    simpa only [map_pow, map_add, map_mul, map_sub, map_one, map_ofNat] using congrArg σ hx
  constructor
  · exact (of_integral_bound (by norm_num) hI (fun σ => (norm_of_cubic (hmap σ)).le)).trans
      (by convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1; norm_num)
  · have hkI : IsIntegral ℤ (-7+6*x-x*x) :=
      by simpa only [Int.cast_neg, Int.cast_ofNat] using
        ((isIntegral_intCast (-7)).add ((isIntegral_intCast 6).mul hI)).sub (hI.mul hI)
    have hkBound (σ : K →+* ℂ) : ‖σ (-7+6*x-x*x)‖ ≤ 23 := by
      simp only [map_sub, map_add, map_mul, map_neg, map_ofNat]
      have h := norm_of_cubic (hmap σ)
      calc
        _ ≤ (‖(-7 : ℂ)‖+‖6*(σ x)‖)+‖(σ x)*(σ x)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = 7+6*‖σ x‖+‖σ x‖*‖σ x‖ := by
          rw [norm_neg, norm_mul, norm_mul]
          rw [show ‖(7 : ℂ)‖ = (7 : ℝ) from Complex.norm_natCast 7,
            show ‖(6 : ℂ)‖ = (6 : ℝ) from Complex.norm_natCast 6]
        _ ≤ _ := by
          have hh := mul_le_mul h.le h.le (norm_nonneg (σ x)) (by norm_num : (0 : ℝ) ≤ 2)
          nlinarith only [h, hh]
    apply (of_integral_bound (by norm_num) hkI hkBound).trans
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 23)
      (by norm_num : (23 : ℝ) ≤ (3/2)^8)
    rw [Real.log_pow] at h
    have hs := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)
    norm_num at h hs
    linarith

private theorem normalized_div_le {K : Type*} [Field K] [NumberField K] (x y : K) :
    normalizedLogHeight (x/y) ≤ normalizedLogHeight x + normalizedLogHeight y := by
  unfold normalizedLogHeight
  rw [← add_div, show x/y = x*y⁻¹ from div_eq_mul_inv _ _]
  apply div_le_div_of_nonneg_right _ (degree_pos K).le
  simpa only [logHeight₁_inv] using logHeight₁_mul_le x y⁻¹

private theorem normalized_pow {K : Type*} [Field K] [NumberField K] (x : K) (d : ℕ) :
    normalizedLogHeight (x^d) = (d : ℝ)*normalizedLogHeight x := by
  unfold normalizedLogHeight
  rw [logHeight₁_pow, mul_div_assoc]

private theorem normalized_one_sub_le {K : Type*} [Field K] [NumberField K] (x : K) :
    normalizedLogHeight (1-x) ≤ 1 + normalizedLogHeight x := by
  unfold normalizedLogHeight
  have hN := degree_pos K
  have hlog : Real.log 2 ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have h := logHeight₁_sub_le (1 : K) x
  rw [NumberField.totalWeight_eq_finrank, logHeight₁_one, add_zero] at h
  have h₁ := mul_le_mul_of_nonneg_left hlog hN.le
  rw [mul_one] at h₁
  apply (div_le_iff₀ hN).2
  rw [add_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  linarith

def fieldKappa {K : Type*} [Field K] (x : K) : K := -7+6*x-x*x

/-- Normalized heights of the rotations and offsets used in both forms. -/
theorem input_height_bounds {K : Type*} [Field K] [NumberField K] (a b c : K)
    (ha : a^3 = 2*a^2-a+1) (hb : b^3 = 2*b^2-b+1) (hc : c^3 = 2*c^2-c+1) :
    normalizedLogHeight (b/c) ≤ 2 ∧ normalizedLogHeight (fieldKappa c / fieldKappa b) ≤ 8 ∧
      ∀ d : ℕ, 0 < d →
        normalizedLogHeight ((fieldKappa c / fieldKappa b) *
          ((1-(b/a)^d)/(1-(c/a)^d))) ≤ 14*(d : ℝ) := by
  obtain ⟨hA, _⟩ := cubic_height_bounds ha
  obtain ⟨hB, hKB⟩ := cubic_height_bounds hb
  obtain ⟨hC, hKC⟩ := cubic_height_bounds hc
  have hη : normalizedLogHeight (fieldKappa c / fieldKappa b) ≤ 8 :=
    (normalized_div_le _ _).trans (by unfold fieldKappa; linarith)
  refine ⟨(normalized_div_le _ _).trans (by linarith), hη, ?_⟩
  intro d hd
  let x := 1-(b/a)^d
  let y := 1-(c/a)^d
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have honeSubPow (r : K) (hr : normalizedLogHeight r ≤ 1) :
      normalizedLogHeight (1-(r/a)^d) ≤ 1+2*(d : ℝ) := by
    have h := normalized_one_sub_le ((r/a)^d)
    rw [normalized_pow] at h
    have hr' : normalizedLogHeight (r/a) ≤ 2 := (normalized_div_le r a).trans (by linarith)
    have hd' := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have hX : normalizedLogHeight x ≤ 1+2*(d : ℝ) := honeSubPow b hB
  have hY : normalizedLogHeight y ≤ 1+2*(d : ℝ) := honeSubPow c hC
  have hmul (s t : K) :
      normalizedLogHeight (s*t) ≤ normalizedLogHeight s + normalizedLogHeight t := by
    unfold normalizedLogHeight
    rw [← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (degree_pos K).le
  change normalizedLogHeight ((fieldKappa c / fieldKappa b)*(x/y)) ≤ _
  exact (hmul _ _).trans (by linarith [normalized_div_le x y])

end SpiderFrequency.TieHeight