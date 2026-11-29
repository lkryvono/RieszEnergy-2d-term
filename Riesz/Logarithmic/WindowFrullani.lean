import Riesz.Logarithmic.WindowCost
import Riesz.Logarithmic.WindowMeasures
import Riesz.Logarithmic.WindowIntegrability
import Riesz.Logarithmic.SignedRepresentation

noncomputable section
open MeasureTheory Filter Set RieszShowcase Riesz.Stationary Riesz.Asymptotics Riesz.Configuration
open SphericalRiesz.Window SphericalRiesz.Neutral Riesz.Analysis
open scoped ENNReal Topology CompactlySupported

namespace SphericalRiesz.Localization

theorem window_frullani_of_diagonal_and_integrals (d : ℕ)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hn : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) (η : CountingConfiguration d) :
    let φ := angularScaledCompactWindow d χ L hL
    let ψ := logCorrectionDensity d h L hL
    let μ : Measure (Rd d) := positiveWindow d φ ψ η
    let ν : Measure (Rd d) := negativeWindow d φ ψ η
    let k := fun z : Rd d × Rd d => LogCube.logKernel d z.1 z.2
    signedDiagMass d μ ν = logWindowDiagonal d χ L hL η →
      Integrable k (μ.prod μ) → Integrable k (μ.prod ν) → Integrable k (ν.prod ν) →
      let f := fun u => (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η * (1-Real.exp (-u))) / u
      IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), f u) = 2 * logWindowCost d χ h L hL η := by
  intro φ ψ μ ν k hdiag haa hab hbb
  have hφ : ∀ x, 0 ≤ φ x := angularScaledCompactWindow_nonneg d χ hχ L hL
  have hψ : ∀ x, 0 ≤ ψ x := logCorrectionDensity_nonneg d h hh L hL
  have hnψ : ∫ x, ψ x = 1 := by
    have hprob := logCorrectionDensity_prob d h hh hn L hL
    haveI : IsProbabilityMeasure (cutoffMeasure d volume ψ : Measure (Rd d)) := hprob
    rw [← scaledCutoff_real_mass d volume ψ hψ, probReal_univ]
  have hmass := (window_masses d φ ψ η hφ hψ hnψ).1
  have hξ : μ.toSignedMeasure - ν.toSignedMeasure = negativeR1ScaledInput d χ h L hL η :=
    window_signed d χ h L hL η
  have he : neutralProfile d μ ν =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun u => (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η * (1-Real.exp (-u))) / u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [logWindowHeat, neutralProfile, ← hξ, signedGaussian_of_sub d u hu.le μ ν, hdiag]
  have hJ : logWindowCost d χ h L hL η = differenceKernelQuadratic (LogCube.logKernel d) μ ν := by
    rw [logWindowCost, ← hξ, signedLog_of_sub d μ ν haa hab hbb]
  obtain ⟨hi, heq⟩ := neutral_frullani d μ ν hmass haa hab hbb
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans (heq.trans (congrArg (2 * ·) hJ.symm))⟩

theorem window_frullani_ae (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hn : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ η ∂countingLawOfSimple d P,
      let f := fun u => (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η * (1-Real.exp (-u))) / u
      IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), f u) = 2 * logWindowCost d χ h L hL η := by
  filter_upwards [countingLawOfSimple_ae_simple_of_admissible d P hP] with η hs
  let φ := angularScaledCompactWindow d χ L hL
  let ψ := logCorrectionDensity d h L hL
  have hp : ∀ x, 0 ≤ φ x := angularScaledCompactWindow_nonneg d χ hχ L hL
  obtain ⟨haa, hab, hbb⟩ := window_log_integrable d hd φ ψ η hs
  exact window_frullani_of_diagonal_and_integrals d χ h hχ hh hn L hL η
    (window_diagonal d (by omega) φ ψ η hs hp) haa hab hbb

end SphericalRiesz.Localization
