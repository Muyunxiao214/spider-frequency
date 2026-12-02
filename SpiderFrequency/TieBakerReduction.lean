module

public import SpiderFrequency.TieHeight
public import SpiderFrequency.TieLogarithms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieBakerReduction

open TieHeight TieIntervalCertificate TieSpectralReduction TieNumberField TieLogarithms

noncomputable def bakerConstant (d : ℕ) : ℝ :=
  18 * (4 : ℕ).factorial * (3 : ℝ)^4 * (32*(d : ℝ))^5 * Real.log (6*(d : ℝ))

noncomputable def modifiedHeight {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (x : K) : ℝ :=
  let d : ℝ := Module.finrank ℚ K
  max (normalizedLogHeight x) (max (‖Complex.log (σ x)‖/d) (1/d))

/-- The three-term specialization of the Baker–Wüstholz statement. The integer
coefficients are 1, n and 2j. Their absolute values are bounded by n+3. -/
def BakerWustholzThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (μ u : K) (n : ℕ) (j : ℤ),
    μ ≠ 0 → u ≠ 0 → 2 ≤ n → |2*j| ≤ (n : ℤ)+2 →
    unitLinearForm (σ μ) (σ u) n j ≠ 0 →
    -(bakerConstant (Module.finrank ℚ K) *
      max (Real.log ((n : ℝ)+3)) (1/(Module.finrank ℚ K : ℝ)) *
      (modifiedHeight σ μ * modifiedHeight σ u * modifiedHeight σ (-1))) ≤
    Real.log ‖unitLinearForm (σ μ) (σ u) n j‖

private theorem constant_bound {d : ℕ} (hd : 1 ≤ d) (hD : d ≤ 6) :
    0 ≤ bakerConstant d ∧ bakerConstant d < 4*10^16 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDR : (d : ℝ) ≤ 6 := by exact_mod_cast hD
  have hl : 0 ≤ Real.log (6*(d : ℝ)) := Real.log_nonneg (by linarith)
  have h36 : Real.log (36 : ℝ) ≤ 4 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 36)
      (by norm_num : (36 : ℝ) ≤ (6/5)^20)
    rw [Real.log_pow] at h
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6/5)
    norm_num at h h'
    linarith
  have hld : Real.log (6*(d : ℝ)) ≤ 4 :=
    (Real.log_le_log (by linarith : (0 : ℝ) < 6*(d : ℝ)) (by linarith : 6*(d : ℝ) ≤ 36)).trans h36
  unfold bakerConstant
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 18 * (4 : ℕ).factorial * (3 : ℝ)^4 * (32*6)^5 * 4 := by gcongr
    _ < _ := by norm_num [Nat.factorial]

private theorem modifiedHeight_nonneg {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (x : K) : 0 ≤ modifiedHeight σ x :=
  (div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)).trans (le_max_left _ _)

private theorem modifiedHeight_le {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {x : K} (hx : ‖σ x‖ = 1) {H : ℝ} (hH : 4 ≤ H) (hHx : normalizedLogHeight x ≤ H) :
    modifiedHeight σ x ≤ H := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  have hd0 : 0 < (Module.finrank ℚ K : ℝ) := by linarith
  have h₁ := norm_sub_le (σ x) 1
  rw [hx, norm_one] at h₁
  have h₂ := log_norm_le_two_chord hx
  have h₃ := mul_le_mul_of_nonneg_left hd (show 0 ≤ H by linarith)
  unfold modifiedHeight
  exact max_le hHx (max_le ((div_le_iff₀ hd0).2 (by linarith)) ((div_le_iff₀ hd0).2 (by linarith)))

private theorem form_bound {K : Type} [Field K] [NumberField K] (BW : BakerWustholzThree)
    (hD : Module.finrank ℚ K ≤ 6) (σ : K →+* ℂ) (μ u : K)
    (hμ : ‖σ μ‖ = 1) (hu : ‖σ u‖ = 1) {H : ℝ} (hH : 4 ≤ H)
    (hHμ : normalizedLogHeight μ ≤ H) (hHu : normalizedLogHeight u ≤ 2)
    (n : ℕ) (j : ℤ) (hn : 2 ≤ n) (hj : |2*j| ≤ (n : ℤ)+2)
    (h : unitLinearForm (σ μ) (σ u) n j ≠ 0) :
    -(7*10^17*H*Real.log ((n : ℝ)+3)) < Real.log ‖unitLinearForm (σ μ) (σ u) n j‖ := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hd
  have hd0 : 0 < (Module.finrank ℚ K : ℝ) := by linarith
  obtain ⟨hC0, hC⟩ := constant_bound hd hD
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log ((n : ℝ)+3) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hμ' : modifiedHeight σ μ ≤ H := modifiedHeight_le σ hμ hH hHμ
  have hu' : modifiedHeight σ u ≤ 4 := modifiedHeight_le σ hu le_rfl (hHu.trans (by norm_num))
  have hminus : modifiedHeight σ (-1) ≤ 4 := by
    apply modifiedHeight_le σ (by simp) le_rfl
    simp [normalizedLogHeight, Height.logHeight₁_neg]
  have hμ0 : μ ≠ 0 := by intro he; simp [he] at hμ
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hbound := BW K σ μ u n j hμ0 hu0 hn hj h
  have hmax : (1 : ℝ)/(Module.finrank ℚ K : ℝ) ≤ Real.log ((n : ℝ)+3) :=
    ((div_le_iff₀ hd0).2 (by linarith : (1 : ℝ) ≤ 1*(Module.finrank ℚ K : ℝ))).trans hlog
  rw [max_eq_left hmax] at hbound
  have hproduct : bakerConstant (Module.finrank ℚ K) * Real.log ((n : ℝ)+3) *
      (modifiedHeight σ μ * modifiedHeight σ u * modifiedHeight σ (-1)) ≤
      (4*10^16 : ℝ)*Real.log ((n : ℝ)+3)*(H*4*4) := by
    have hm0 := modifiedHeight_nonneg σ μ
    have hu0' := modifiedHeight_nonneg σ u
    have hn0 := modifiedHeight_nonneg σ (-1)
    gcongr
  have hpos := mul_pos (show 0 < H by linarith) (show 0 < Real.log ((n : ℝ)+3) by linarith)
  nlinarith only [hbound, hproduct, hpos]

theorem effectiveFormBounds_of_baker (BW : BakerWustholzThree) : EffectiveFormBounds := by
  intro a ha hu hr n m hn hm
  obtain ⟨F, hFfin, hF, hA, hB, hC⟩ := exists_root_field a ha hu hr
  let _ : NumberField F := ⟨⟩
  let σ : F →+* ℂ := F.val.toRingHom
  let A : F := ⟨(a : ℂ), hA⟩
  let B : F := ⟨beta a, hB⟩
  let C : F := ⟨star (beta a), hC⟩
  have hroot {x : F} (he : rootEquation (σ x)) : x^3 = 2*x^2-x+1 := by
    apply σ.injective
    simpa only [map_pow, map_mul, map_ofNat, map_sub, map_add, map_one, rootEquation] using he
  let u := B/C
  let η := fieldKappa C / fieldKappa B
  let d := m-n
  let ηd := η * ((1-(B/A)^d)/(1-(C/A)^d))
  have hd : 0 < d := by dsimp [d]; omega
  have hmap (x : F) : σ (fieldKappa x) = kappa (σ x) := by
    unfold fieldKappa kappa
    simp only [map_sub, map_add, map_mul, map_neg, map_ofNat]
  have hex : σ u = rotation a := by
    unfold u rotation
    rw [map_div₀]
    rfl
  have hηex : σ η = offset a := by
    unfold η offset
    rw [map_div₀, hmap, hmap]
    rfl
  have hηdex : σ ηd = gapOffset a d := by
    unfold ηd gapOffset
    dsimp only
    simp only [map_mul, map_div₀, map_sub, map_one, map_pow, hηex, star_sub, star_one, star_pow]
    have hs : star (ratio a) = star (beta a)/(a : ℂ) := by
      unfold ratio
      rw [star_div₀, show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal _]
    rw [hs]
    rfl
  obtain ⟨huH, hηH, hηdH⟩ := input_height_bounds A B C
    (hroot (alpha_root hr)) (hroot (beta_root ha hu hr)) (hroot (gamma_root ha hu hr))
  have hunit : ‖σ u‖ = 1 := hex ▸ rotation_norm ha hu
  have hunitη : ‖σ η‖ = 1 := hηex ▸ offset_norm ha hu
  have hunitηd : ‖σ ηd‖ = 1 := hηdex ▸ gap_offset_norm ha hu d hd
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log ((n : ℝ)+3) := Real.log_pos (by linarith)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · intro j hj hne
    have he := form_bound BW hF σ η u hunitη hunit (by norm_num) hηH huH n j hn hj
      (by rw [hηex, hex]; exact hne)
    rw [hηex, hex] at he
    linarith
  · intro j hj hne
    have he := form_bound BW hF σ ηd u hunitηd hunit (by linarith) (hηdH d hd) huH n j hn hj
      (by rw [hηdex, hex]; exact hne)
    rw [hηdex, hex] at he
    have hp := mul_pos (show 0 < (d : ℝ) by linarith) hlog
    change -(10^19*(d : ℝ)*Real.log ((n : ℝ)+3)) < _
    nlinarith only [he, hp]

open Semantics in
theorem no_graph_tie_of_baker (BW : BakerWustholzThree) (b c : ℕ) (hb : 4 ≤ b) (hbc : b < c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    ¬ (isHighest (spider L) p ∧ isHighest (spider L) q) :=
  no_graph_tie_of_effective_log_bounds (effectiveLogBounds_of_form_bounds (effectiveFormBounds_of_baker BW))
    b c hb hbc

open Semantics in
theorem graph_tie_iff_length_eq_of_baker (BW : BakerWustholzThree) (b c : ℕ) (hb : 4 ≤ b) (hbc : b ≤ c) :
    let L := threeLengths 3 b c
    let p := leafNeighbor L 1 (by change 2 ≤ b; omega)
    let q := leafNeighbor L 2 (by change 2 ≤ c; omega)
    (isHighest (spider L) p ∧ isHighest (spider L) q) ↔ b = c := by
  intro L p q
  constructor
  · intro ht
    exact (lt_or_eq_of_le hbc).resolve_left
      (fun hlt => no_graph_tie_of_baker BW b c hb hlt ht)
  · rintro rfl
    exact (graph_tie b b hb le_rfl).2 (mul_comm ..)

end SpiderFrequency.TieBakerReduction