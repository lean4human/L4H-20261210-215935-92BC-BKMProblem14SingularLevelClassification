import Mathlib

def wishpool_target_prop : Prop :=
  ∀ a4 a3 a2 a1 a0 : ℝ,
    let c : Polynomial ℝ :=
      Polynomial.X ^ 5 + Polynomial.C a4 * Polynomial.X ^ 4 +
        Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
        Polynomial.C a1 * Polynomial.X + Polynomial.C a0
    let g₁ (w z : ℝ) : ℝ :=
      -(w ^ 3) + 2 * w * z + a4 * (w ^ 2 - z) - a3 * w + a2 - a0 / z
    let g₂ (w z : ℝ) : ℝ :=
      z ^ 2 - w ^ 2 * z + a4 * w * z - a3 * z + a1 - (a0 * w) / z
    let hamiltonian (x : Fin 4 → ℝ) : ℝ :=
      (2 * x 2 * x 3 + x 0 * (x 3) ^ 2) / 2 + g₁ (x 0) (x 1)
    let firstIntegral (x : Fin 4 → ℝ) : ℝ :=
      (-((x 2) ^ 2) - 2 * x 0 * x 2 * x 3 + (x 1 - (x 0) ^ 2) * (x 3) ^ 2) / 2
        - g₂ (x 0) (x 1)
    let singularLevel (h f : ℝ) : Prop :=
      ∃ x : Fin 4 → ℝ, x 1 ≠ 0 ∧ 0 ≤ (x 0) ^ 2 - 4 * x 1 ∧
        hamiltonian x = h ∧ firstIntegral x = f ∧
          ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
            a • fderiv ℝ hamiltonian x + b • fderiv ℝ firstIntegral x = 0
    let separationPolynomial (h f : ℝ) : Polynomial ℝ :=
      Polynomial.C h * Polynomial.X ^ 2 - Polynomial.C f * Polynomial.X - c
    0 < a0 →
      (∃ r : Fin 5 → ℝ, Function.Injective r ∧ ∀ i, c.eval (r i) = 0) →
        ∀ h f : ℝ,
          singularLevel h f ↔
            ∃ root : ℝ, (separationPolynomial h f).eval root = 0 ∧
              (separationPolynomial h f).derivative.eval root = 0
