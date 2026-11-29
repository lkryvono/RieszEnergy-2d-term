import Showcase
import Lean.Util.CollectAxioms

/-! The expected type below is taken from the public statement in the manuscript's
original Showcase.lean. Elaboration checks every hypothesis and both conclusions. -/

open Filter MeasureTheory SphericalRiesz
open scoped Asymptotics Topology

namespace RieszAudit

def ExpectedTheorem : Prop :=
  ∀ (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs_lower : -2 < s) (hs_upper : s < (d : ℝ)),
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
          =o[atTop] (fun N : ℕ => (N : ℝ)))

example : ExpectedTheorem := SphericalRiesz.theorem_1_1

run_cmd
  let deps ← Lean.collectAxioms ``SphericalRiesz.theorem_1_1
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := deps.filter fun ax => !allowed.contains ax
  unless extra.isEmpty do
    throwError "Theorem 1.1 uses unapproved axioms: {extra}"

#print axioms SphericalRiesz.theorem_1_1

end RieszAudit
