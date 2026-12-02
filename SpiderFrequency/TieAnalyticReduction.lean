module

public import SpiderFrequency.ThreeArmsGraph
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieAnalyticReduction

open TieResidues

def certificateExponent : ℕ := 990012489616491554877565887141756179372989931837

theorem norm_pow_sub_pow (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z^k - w^k‖ ≤ (k : ℝ) * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖z^(k+1)-w^(k+1)‖ = ‖(z^k-w^k)*z + w^k*(z-w)‖ := by
        congr 1
        rw [pow_succ, pow_succ]
        ring
      _ ≤ ‖(z^k-w^k)*z‖ + ‖w^k*(z-w)‖ := norm_add_le _ _
      _ = ‖z^k-w^k‖ + ‖z-w‖ := by
        rw [norm_mul, norm_mul, hz, norm_pow, hw, one_pow, mul_one, one_mul]
      _ ≤ ((k+1 : ℕ) : ℝ) * ‖z-w‖ := by
        push_cast
        linarith only [ih]

theorem rotate_bound (u η : ℂ) (hu : ‖u‖ = 1) (hη : ‖η‖ = 1) (n q : ℕ) :
    ‖η^q-1‖ ≤ (q : ℝ)*‖η*u^n-1‖ + (n : ℝ)*‖u^q-1‖ := by
  have hηu : ‖η*u^n‖ = 1 := by simp [norm_pow, hu, hη]
  have huq : ‖u^q‖ = 1 := by simp [norm_pow, hu]
  have hidentity : η^q-1 = ((η*u^n)^q-1) - η^q*((u^q)^n-1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n q]
    ring
  calc
    ‖η^q-1‖ ≤ ‖(η*u^n)^q-1‖ + ‖η^q*((u^q)^n-1)‖ := hidentity ▸ norm_sub_le _ _
    _ = ‖(η*u^n)^q-1‖ + ‖(u^q)^n-1‖ := by simp [norm_pow, hη]
    _ ≤ _ := add_le_add (by simpa using norm_pow_sub_pow (η*u^n) 1 hηu (by simp) q)
      (by simpa using norm_pow_sub_pow (u^q) 1 huq (by simp) n)

private theorem tail_bound (k : ℕ) (hk : 250 ≤ k) :
    (certificateExponent : ℝ)*120*(4/7 : ℝ)^k < 1/1000 := by
  have hexp : (4/7 : ℝ)^k ≤ (4/7 : ℝ)^250 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp (by positivity))
  norm_num [certificateExponent]

/-- The two circular approximations rule out `m ≥ 250` once a global upper bound is known. -/
theorem cutoff (u η : ℂ) (ηgap : ℕ → ℂ) (hu : ‖u‖ = 1) (hη : ‖η‖ = 1)
    (hunit : ∀ d, 0 < d → ‖ηgap d‖ = 1)
    (hclose : ‖u^certificateExponent-1‖ < (1 : ℝ)/10^48)
    (hsep : (1 : ℝ)/100 < ‖η^certificateExponent-1‖)
    (hsepGap : ∀ d, 0 < d → d < 250 → (1 : ℝ)/100 < ‖(ηgap d)^certificateExponent-1‖)
    (n m : ℕ) (hnm : n < m) (hn : n < 10^45)
    (hfirst : ‖η*u^n-1‖ ≤ 48*(4/7 : ℝ)^(m-n))
    (hsecond : ‖ηgap (m-n)*u^n-1‖ ≤ 120*(4/7 : ℝ)^m) : m < 250 := by
  have hnR : (n : ℝ) < 10^45 := by exact_mod_cast hn
  have hbudget : (n : ℝ)*‖u^certificateExponent-1‖ < 1/1000 := by
    calc
      _ ≤ (10 : ℝ)^45 * ‖u^certificateExponent-1‖ := mul_le_mul_of_nonneg_right hnR.le (norm_nonneg _)
      _ < (10 : ℝ)^45 * (1/10^48) := mul_lt_mul_of_pos_left hclose (by positivity)
      _ = 1/1000 := by norm_num
  have hgap : m-n < 250 := by
    by_contra h
    have htail := tail_bound (m-n) (by omega)
    have he1 : ‖η*u^n-1‖ ≤ 120*(4/7 : ℝ)^(m-n) := by
      exact hfirst.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have he2 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ (certificateExponent : ℝ))
    have hr := rotate_bound u η hu hη n certificateExponent
    linarith
  by_contra hm
  have htail := tail_bound m (by omega)
  have he := mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ (certificateExponent : ℝ))
  have hr := rotate_bound u (ηgap (m-n)) hu (hunit _ (by omega)) n certificateExponent
  have hs := hsepGap (m-n) (by omega) hgap
  linarith

/-- Conditional on the stated complex bounds, the existing kernel-verified residue
restriction finishes the unbounded integer determinant claim. -/
theorem no_distinct_tie_of_bounds (u η : ℂ) (ηgap : ℕ → ℂ) (hu : ‖u‖ = 1) (hη : ‖η‖ = 1)
    (hunit : ∀ d, 0 < d → ‖ηgap d‖ = 1)
    (hclose : ‖u^certificateExponent-1‖ < (1 : ℝ)/10^48)
    (hsep : (1 : ℝ)/100 < ‖η^certificateExponent-1‖)
    (hsepGap : ∀ d, 0 < d → d < 250 → (1 : ℝ)/100 < ‖(ηgap d)^certificateExponent-1‖)
    (hestimates : ∀ n m : ℕ, 2 ≤ n → n < m → delta n m = 0 →
      n < 10^45 ∧ ‖η*u^n-1‖ ≤ 48*(4/7 : ℝ)^(m-n) ∧
        ‖ηgap (m-n)*u^n-1‖ ≤ 120*(4/7 : ℝ)^m)
    (n m : ℕ) (hn : 2 ≤ n) (hm : n < m) : delta n m ≠ 0 := by
  intro hzero
  obtain ⟨hnUpper,hfirst,hsecond⟩ := hestimates n m hn hm hzero
  have hcut := cutoff u η ηgap hu hη hunit hclose hsep hsepGap n m hm hnUpper hfirst hsecond
  have he := (delta_eq_zero_iff n m).1 hzero
  have hres := length_residue_restriction (n+2) (m+2) (by omega) (by omega) (by simpa using he)
  have hb := bound_of_allowedLengths (n+2) (m+2) (by omega) hres
  omega

/-- The elementary step following the two logarithmic forms, with deliberately loose constants. -/
theorem index_cap_real (x : ℝ) (hx : 2 ≤ x) (hb : x < 9*10^38*(Real.log (x+3))^2) : x < 10^45 := by
  by_contra h
  let N : ℝ := 10^45
  have hN : 0 < N := by dsimp [N]; positivity
  have hxN : N ≤ x := le_of_not_gt h
  have hxPos : 0 < x := hN.trans_le hxN
  have ht : 1 ≤ x/N := (le_div_iff₀ hN).2 (by simpa using hxN)
  let t := Real.sqrt (x/N)
  have htone : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt ht
  have htsq : t^2 = x/N := Real.sq_sqrt (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlog10 : Real.log 10 ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    norm_num at h
    exact h
  have hNlog : Real.log (2*N) ≤ 406 := by
    dsimp [N]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hlog2, hlog10]
  have hlogt : Real.log (x/N) ≤ 2*(t-1) := by
    rw [← htsq, Real.log_pow]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
    norm_num only [Nat.cast_ofNat]
    linarith only [hlog]
  have hl : Real.log (x+3) ≤ 406*t := by
    have hx3 : x+3 ≤ 2*x := by
      have hbig : (3 : ℝ) ≤ N := by norm_num [N]
      linarith
    have hh := Real.log_le_log (by positivity : 0 < x+3) hx3
    have he : 2*x = (2*N)*(x/N) := by field_simp [hN.ne']
    rw [he, Real.log_mul (by positivity) (by positivity)] at hh
    refine hh.trans ((add_le_add hNlog hlogt).trans ?_)
    have hnonneg : 0 ≤ (404 : ℝ)*(t-1) := mul_nonneg (by norm_num) (sub_nonneg.mpr htone)
    linarith only [hnonneg]
  have hlpos : 0 ≤ Real.log (x+3) := Real.log_nonneg (by linarith)
  have hsq : (Real.log (x+3))^2 ≤ (406*t)^2 := by gcongr
  rw [mul_pow, htsq] at hsq
  have hcoef : (9*10^38*406^2/N : ℝ) < 1 := by norm_num [N]
  have hle := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 9*10^38)
  have hid : (9*10^38 : ℝ)*(406^2*(x/N)) = (9*10^38*406^2/N)*x := by ring
  rw [hid] at hle
  exact (not_lt_of_ge (hle.trans (by simpa using (mul_lt_mul_of_pos_right hcoef hxPos).le))) hb

open Semantics in
theorem no_graph_tie_of_determinants
    (h : ∀ n m, 2 ≤ n → n < m → delta n m ≠ 0) (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    ¬ (isHighest (spider L) p ∧ isHighest (spider L) q) := by
  intro L p q ht
  have he := (graph_tie b c hb hbc.le).1 ht
  exact h (b-2) (c-2) (by omega) (by omega) ((delta_eq_zero_iff (b-2) (c-2)).2 he)

end SpiderFrequency.TieAnalyticReduction
