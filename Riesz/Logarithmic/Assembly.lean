import Riesz.PowerLimit
import Riesz.AsymptoticIdentities

noncomputable section

open Filter
open scoped Asymptotics Topology

namespace SphericalRiesz

/-- The logarithmic remainder per particle in the unit-density normalization. -/
def logNormalizedEnergy (d N : ℕ) : ℝ :=
  (𝓔 d 0 N - V d 0 * (N : ℝ) ^ 2) / (N : ℝ)
    + Real.log N / d - Real.log (ω d) / d

/-- The normalized limit and the public logarithmic expansion are equivalent, with the
same coefficient. The event `0 < N` has full tail at infinity. -/
theorem logarithmic_expansion_iff (d : ℕ) (e : ℝ) :
    ((fun N : ℕ => 𝓔 d 0 N -
        (V d 0 * (N : ℝ) ^ 2 - (N : ℝ) / d * Real.log N
         + (e + Real.log (ω d) / d) * (N : ℝ))) =o[atTop] (fun N : ℕ => (N : ℝ))) ↔
      Tendsto (logNormalizedEnergy d) atTop (𝓝 e) := by
  let err (N : ℕ) := 𝓔 d 0 N -
    (V d 0 * (N : ℝ) ^ 2 - (N : ℝ) / d * Real.log N +
      (e + Real.log (ω d) / d) * (N : ℝ))
  have hpos : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun N hN => Nat.cast_ne_zero.mpr hN.ne'
  have heq : (fun N : ℕ => err N / (N : ℝ)) =ᶠ[atTop]
      (fun N => logNormalizedEnergy d N - e) := by
    filter_upwards [hpos] with N hN
    simpa only [err, logNormalizedEnergy, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      using SphericalEnergyAudit.logErrorQuot (𝓔 d 0 N) (V d 0) (N : ℝ)
        (Real.log N / d) (Real.log (ω d) / d) e hN
  exact (Asymptotics.isLittleO_iff_tendsto' (f := err)
    (hpos.mono fun _ hn hz => (hn hz).elim)).trans
      ((tendsto_congr' heq).trans tendsto_sub_nhds_zero_iff)

/-- Theorem 1.1 follows from existence of the normalized limit in the logarithmic case. -/
theorem theorem_1_1_of_log_limit (d : ℕ) (s : ℝ)
    (hd : 2 ≤ d) (hs_lower : -2 < s) (hs_upper : s < (d : ℝ))
    (hlog : s = 0 → ∃ e : ℝ, Tendsto (logNormalizedEnergy d) atTop (𝓝 e)) :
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
  by_cases hs : s = 0
  · obtain ⟨e, he⟩ := hlog hs
    exact ⟨e, fun h => (h hs).elim, fun _ => (logarithmic_expansion_iff d e).2 he⟩
  · obtain ⟨e, he⟩ := theorem_1_1_nonzero d s hd hs_lower hs_upper hs
    exact ⟨e, fun _ => he, fun h => (hs h).elim⟩

end SphericalRiesz
