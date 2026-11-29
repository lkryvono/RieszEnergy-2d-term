import Riesz.Logarithmic.Convergence
import Riesz.Logarithmic.ReverseComparison

/-! Theorem 1.1 of the manuscript, with the same public definitions and statement. -/

noncomputable section
open Filter MeasureTheory
open scoped Asymptotics Topology

namespace SphericalRiesz

/-- The normalized optimal logarithmic energy converges through all point counts. -/
theorem logarithmic_limit (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (logNormalizedEnergy d) atTop (𝓝 (logStationaryCoefficient d)) :=
  logarithmic_limit_of_cube_comparison d hd (LogCube.log_bStar_le_stationaryCoefficient d hd)

/-- Theorem 1.1. The same real coefficient appears in both forms of
the power-law expansion, and at s = 0 it gives the logarithmic expansion. -/
theorem theorem_1_1 (d : ℕ) (s : ℝ)
    (hd : 2 ≤ d) (hs_lower : -2 < s) (hs_upper : s < (d : ℝ)) :
    ∃ e : ℝ,
      (s ≠ 0 →
        ((fun N : ℕ =>
            𝓔 d s N - (V d s * (N : ℝ) ^ 2
              + e / (ω d) ^ (s / d) * (N : ℝ) ^ (1 + s / d)))
          =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 + s / d))) ∧
        Tendsto (fun N : ℕ =>
          (ω d) ^ (s / d) * (𝓔 d s N - V d s * (N : ℝ) ^ 2)
            / (N : ℝ) ^ (1 + s / d)) atTop (𝓝 e)) ∧
      (s = 0 →
        (fun N : ℕ =>
          𝓔 d 0 N - (V d 0 * (N : ℝ) ^ 2
            - (N : ℝ) / d * Real.log N
            + (e + Real.log (ω d) / d) * (N : ℝ)))
          =o[atTop] (fun N : ℕ => (N : ℝ))) := by
  exact theorem_1_1_of_log_limit d s hd hs_lower hs_upper
    (fun _ => ⟨logStationaryCoefficient d, logarithmic_limit d hd⟩)

end SphericalRiesz
