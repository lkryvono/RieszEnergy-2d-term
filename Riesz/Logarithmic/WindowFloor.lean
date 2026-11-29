import Riesz.Logarithmic.WindowFrullani
import Riesz.Logarithmic.BadEvent
import Riesz.Logarithmic.ReverseScales

noncomputable section
open Filter MeasureTheory Set RieszShowcase Riesz.Stationary Riesz.Negative Riesz.Configuration
open SphericalRiesz.Window SphericalRiesz.Neutral
open scoped ENNReal Topology CompactlySupported

namespace SphericalRiesz.Localization

private theorem cutoff_integral_le_one (d : ℕ) (χ : C_c(Rd d,ℝ)) (hc : ∀ x, χ x ≤ 1)
    (hs : tsupport χ ⊆ cube d 1) : (∫ x, χ x) ≤ 1 := by
  let S := cube d (1:ℝ)
  letI : IsFiniteMeasure (volume.restrict S) := by
    simpa only [Nat.cast_one] using cube_background_isFiniteMeasure d 1
  have hh : Function.support (χ : Rd d → ℝ) ⊆ S := (subset_tsupport χ).trans hs
  have he : (∫ x in S, χ x) = ∫ x, χ x := by
    rw [← integral_indicator (measurableSet_cube d 1), Set.indicator_eq_self.mpr hh]
  have hm := integral_mono (χ.integrable (μ := (volume:Measure (Rd d)))).integrableOn
    (integrable_const (μ := volume.restrict S) (1:ℝ)) hc
  rw [he, setIntegral_const, smul_eq_mul, mul_one] at hm
  simpa [S,measureReal_def,volume_cube] using hm

private theorem correction_integral (d : ℕ) (h : C_c(Rd d,ℝ)) (hh : ∀x, 0 ≤ h x)
    (hn : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) :
    (∫ x, logCorrectionDensity d h L hL x) = 1 := by
  haveI := logCorrectionDensity_prob d h hh hn L hL
  rw [← scaledCutoff_real_mass d volume _ (logCorrectionDensity_nonneg d h hh L hL), probReal_univ]


/-- A single constant controls the loss from rejecting bad inputs at every cube size. -/
theorem logWindowCost_ambient_floor (d : ℕ) (hd : 2 ≤ d) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (hm : 0 < m) (P : ConfigurationLaw d) (_hP : Admissible d P)
      (χ h : C_c(Rd d,ℝ)), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) → (∀ x, 0 ≤ h x ∧ h x ≤ H) →
      (∫ x, h x) = 1 → tsupport χ ⊆ cube d 1 →
      let hL : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
      let φ := angularScaledCompactWindow d χ (m:ℝ) hL
      let V := (m:ℝ)^d
      ∀ᵐ μ ∂P,
        let D := cubeCutoffDiscrepancy d m φ μ;
        -(C * (V + |D| + D^2 / V)) ≤ logWindowCost d χ h (m:ℝ) hL (countingOfSimple d μ) := by
  obtain ⟨C,hC,hfloor⟩ := window_cost_lower d (by omega) H hH
  refine ⟨C, hC, ?_⟩
  intro m hm P hP χ h hχ hh hunit hχs hL φ V
  let ψ := logCorrectionDensity d h (m:ℝ) hL
  have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => hχ _
  have hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ H/V := by
    intro x
    refine ⟨logCorrectionDensity_nonneg d h (fun y => (hh y).1) _ hL _, ?_⟩
    change V⁻¹ * h ((m:ℝ)⁻¹ • x) ≤ H/V
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hh _).2 (inv_nonneg.mpr (pow_nonneg hL.le d))
  have hmφ : (∫ x, φ x) ≤ V := by
    rw [show (∫ x, φ x) = V * ∫ x, χ x from log_scaled_window_integral d χ _ hL]
    exact mul_le_of_le_one_right (pow_nonneg hL.le d) (cutoff_integral_le_one d χ (fun x => (hχ x).2) hχs)
  have hφs := LogCube.logScaledCompactWindow_tsupport_subset_cube d χ hχs (m:ℝ) hL
  filter_upwards [hP.2.1] with μ hs
  let η := countingOfSimple d μ
  have hη : η.val = μ := countingOfSimple_val d μ hs
  have hηs : IsSimpleConfiguration d η.val := hη ▸ hs
  obtain ⟨haa,hab,hbb⟩ := window_log_integrable d hd φ ψ η hηs
  have hlow := hfloor φ ψ V η (pow_pos hL d) hηs hφ hψ hmφ
    (correction_integral d h (fun x => (hh x).1) hunit _ hL) haa hab hbb
  have hD : cubeCutoffDiscrepancy d m φ μ = discrepancy d φ η := by
    simpa only [discrepancy,hη] using LogCube.logCubeDiscrepancy_eq_compact d m φ (fun x => (hφ x).1) hφs η
  have hJ : logWindowCost d χ h (m:ℝ) hL η = Riesz.Analysis.differenceKernelQuadratic
      (LogCube.logKernel d) (positiveWindow d φ ψ η) (negativeWindow d φ ψ η) := by
    rw [logWindowCost, ← window_signed d χ h (m:ℝ) hL η]
    exact signedLog_of_sub d _ _ haa hab hbb
  change -(C*(V + |cubeCutoffDiscrepancy d m φ μ| + (cubeCutoffDiscrepancy d m φ μ)^2/V)) ≤
    logWindowCost d χ h (m:ℝ) hL η
  rw [hD, hJ, ← neg_mul]
  exact hlow

end SphericalRiesz.Localization
