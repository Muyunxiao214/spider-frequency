module

public import SpiderFrequency.TieSpectralReduction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

@[expose] public section

namespace SpiderFrequency.TieNumberField

open Polynomial TieIntervalCertificate TieSpectralReduction
open scoped IntermediateField

/-- All three roots lie in one number field of degree at most six. -/
theorem exists_root_field (a : ℝ) (ha : 7/4 < a) (hb : a < 9/5) (hr : rootPoly a = 0) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ 6 ∧
      (a : ℂ) ∈ F ∧ beta a ∈ F ∧ star (beta a) ∈ F := by
  let p : ℚ[X] := X*(X-C 1)^2-C 1
  have hp0 : (X*(X-C (1 : ℚ))^2 : ℚ[X]).Monic :=
    monic_X.mul ((monic_X_sub_C 1).pow 2)
  have hdeg₀ : (X*(X-C (1 : ℚ))^2 : ℚ[X]).natDegree = 3 := by
    rw [monic_X.natDegree_mul ((monic_X_sub_C 1).pow 2), natDegree_X,
      (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]
  have hdeg₁ : (C (1 : ℚ)).degree < (X*(X-C (1 : ℚ))^2 : ℚ[X]).degree := by
    rw [degree_C one_ne_zero, degree_eq_natDegree hp0.ne_zero, hdeg₀]
    decide
  have hp : p.Monic := hp0.sub_of_left hdeg₁
  have hdeg : p.natDegree = 3 := by
    rw [show p = X*(X-C (1 : ℚ))^2-C 1 from rfl,
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hdeg₀]; decide), hdeg₀]
  have hpa : aeval (a : ℂ) p = 0 := by
    simp only [p, aeval_def, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, map_one]
    exact_mod_cast hr
  have haI : IsIntegral ℚ (a : ℂ) := ⟨p, hp, hpa⟩
  let K := ℚ⟮(a : ℂ)⟯
  let A : K := IntermediateField.AdjoinSimple.gen ℚ (a : ℂ)
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional haI
  have hK : Module.finrank ℚ K ≤ 3 := by
    rw [IntermediateField.adjoin.finrank haI, ← hdeg]
    exact natDegree_le_of_dvd (minpoly.dvd ℚ _ hpa) hp.ne_zero
  let q : K[X] := X^2 - (C (2-A)*X - C A⁻¹)
  have hleq : (C (2-A)*X - C A⁻¹ : K[X]).degree ≤ 1 :=
    (degree_sub_le _ _).trans
      (max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide)))
  have hq : q.Monic := monic_X_pow_sub (hleq.trans_lt (by decide))
  have hqdeg : q.natDegree = 2 := by
    have hnat : (C (2-A)*X - C A⁻¹ : K[X]).natDegree ≤ 1 := natDegree_le_of_degree_le hleq
    dsimp [q]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact Nat.lt_succ_of_le hnat),
      natDegree_X_pow]
  have hqβ : aeval (beta a) q = 0 := by
    have hA : algebraMap K ℂ A = (a : ℂ) := rfl
    simp only [q, aeval_def, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_ofNat,
      map_sub, map_ofNat, map_inv₀, hA]
    have h := beta_quadratic ha hb
    rw [Complex.ofReal_inv] at h
    linear_combination h
  have hbI : IsIntegral K (beta a) := ⟨q, hq, hqβ⟩
  let M := K⟮beta a⟯
  let _ : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hbI
  have hM : Module.finrank K M ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hbI, ← hqdeg]
    exact natDegree_le_of_dvd (minpoly.dvd K _ hqβ) hq.ne_zero
  let F := M.restrictScalars ℚ
  have hFfin : FiniteDimensional ℚ F := by
    change FiniteDimensional ℚ M
    exact FiniteDimensional.trans ℚ K M
  have hF : Module.finrank ℚ F ≤ 6 := by
    change Module.finrank ℚ M ≤ 6
    rw [← Module.finrank_mul_finrank ℚ K M]
    exact (Nat.mul_le_mul hK hM).trans (by decide)
  have hA : (a : ℂ) ∈ F := by
    change algebraMap K ℂ A ∈ M
    exact M.algebraMap_mem A
  have hB : beta a ∈ F := IntermediateField.mem_adjoin_simple_self K _
  have hC : star (beta a) ∈ F := by
    rw [show star (beta a) = 2-(a : ℂ)-beta a by linear_combination beta_star_add a]
    exact F.sub_mem (F.sub_mem (F.natCast_mem 2) hA) hB
  exact ⟨F, hFfin, hF, hA, hB, hC⟩

/-- The three algebraic numbers used as logarithm inputs lie in one number
field of degree at most six. -/
theorem exists_input_field (a : ℝ) (ha : 7/4 < a) (hb : a < 9/5) (hr : rootPoly a = 0) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ Module.finrank ℚ F ≤ 6 ∧
      rotation a ∈ F ∧ offset a ∈ F ∧ ∀ d : ℕ, gapOffset a d ∈ F := by
  obtain ⟨F, hFfin, hF, hA, hB, hC⟩ := exists_root_field a ha hb hr
  have hk {x : ℂ} (hx : x ∈ F) : kappa x ∈ F :=
    F.sub_mem (F.add_mem (F.neg_mem (F.natCast_mem 7)) (F.mul_mem (F.natCast_mem 6) hx))
      (F.mul_mem hx hx)
  refine ⟨F, hFfin, hF, F.div_mem hB hC, F.div_mem (hk hC) (hk hB), ?_⟩
  intro d
  have hD := F.pow_mem (F.div_mem hB hA) d
  have hD' := F.pow_mem (F.div_mem hC hA) d
  unfold gapOffset
  dsimp only
  rw [star_sub, star_one, star_pow]
  have hratio : star (ratio a) = star (beta a) / (a : ℂ) := by
    unfold ratio
    rw [star_div₀, show star (a : ℂ) = (a : ℂ) from Complex.conj_ofReal _]
  rw [hratio]
  exact F.mul_mem (F.div_mem (hk hC) (hk hB))
    (F.div_mem (F.sub_mem F.one_mem hD) (F.sub_mem F.one_mem hD'))

end SpiderFrequency.TieNumberField