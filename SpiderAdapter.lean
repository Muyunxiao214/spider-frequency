import ChallengeDeps
import SpiderFrequency.TieBakerReduction
import Mathlib.Tactic

namespace SpiderBWAdapter

open SpiderFrequency.TieBakerReduction SpiderFrequency.TieLogarithms

abbrev PublicBakerWustholzStatement : Prop :=
  ∀ {r : ℕ} (_ : 0 < r) {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : Fin r → K), (∀ i, α i ≠ 0) →
    ∀ (b : Fin r → ℤ) {B : ℕ}, 2 ≤ B → (∀ i, (b i).natAbs ≤ B) →
      (∑ i, (b i : ℂ)*Complex.log (φ (α i))) ≠ 0 →
        Real.log ‖∑ i, (b i : ℂ)*Complex.log (φ (α i))‖ ≥
          -(BakerWustholz.C r (Module.finrank ℚ K) *
            max (Real.log B) (1/(Module.finrank ℚ K : ℝ)) *
            ∏ i, BakerWustholz.modifiedHeight φ (α i))

theorem specialize_public_baker (bw : PublicBakerWustholzStatement) : BakerWustholzThree := by
  intro K _ _ σ μ u n j hμ hu hn hj he
  let xs : Fin 3 → K := ![μ, u, -1]
  let bs : Fin 3 → ℤ := ![1, (n : ℤ), 2*j]
  have hxs (i : Fin 3) : xs i ≠ 0 := by
    fin_cases i <;> simp [xs, hμ, hu]
  have hbs (i : Fin 3) : (bs i).natAbs ≤ n+3 := by
    fin_cases i
    · change (1 : ℤ).natAbs ≤ n+3
      omega
    · change (n : ℤ).natAbs ≤ n+3
      omega
    · change (2*j).natAbs ≤ n+3
      have hh : ((2*j).natAbs : ℤ) ≤ ((n+3 : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hj.trans (by omega)
      exact_mod_cast hh
  have hsum : (∑ i, (bs i : ℂ)*Complex.log (σ (xs i))) = unitLinearForm (σ μ) (σ u) n j := by
    simp [Fin.sum_univ_three, xs, bs, unitLinearForm]
  have h := bw (r := 3) (by decide) σ xs hxs bs (B := n+3) (by omega) hbs
    (by rw [hsum]; exact he)
  rw [hsum] at h
  norm_num [Fin.prod_univ_three, xs, BakerWustholz.modifiedHeight, modifiedHeight,
    SpiderFrequency.TieHeight.normalizedLogHeight, bakerConstant, BakerWustholz.C] at h ⊢
  exact h

#print axioms SpiderBWAdapter.specialize_public_baker

end SpiderBWAdapter