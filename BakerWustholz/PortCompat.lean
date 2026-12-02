import Mathlib.Analysis.Complex.Exponential

theorem bwCexpIntMul (z : ℂ) (b : ℤ) : Complex.exp (b*z) = Complex.exp z ^ b :=
  Complex.exp_intCast_mul b z

theorem bwCexpNatMul (z : ℂ) (b : ℕ) : Complex.exp (b*z) = Complex.exp z ^ b :=
  Complex.exp_natCast_mul b z

theorem bwRexpNatMul (z : ℝ) (b : ℕ) : Real.exp (b*z) = Real.exp z ^ b :=
  Real.exp_natCast_mul b z