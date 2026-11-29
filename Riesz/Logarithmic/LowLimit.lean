import Riesz.Logarithmic.PhysicalFourier
import Riesz.Logarithmic.FourierLimit
import Riesz.Stationary.GridScaleGaussian

/-! Convergence of the low-frequency part of the actual mean-zero localized window. -/
noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Stationary Set
open scoped ENNReal Topology CompactlySupported ContDiff

namespace SphericalRiesz.Localization

/-- The physical integrand of the low-frequency neutralized window. -/
def logLowIntegrand (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) (u : ℝ) : ℝ :=
  u⁻¹ * Riesz.Analysis.signedKernelQuadratic (fun x y : Rd d => Real.exp (-u * ‖x-y‖^2))
    (negativeR1ScaledInput d χ h L hL η)

def logLowEnergy (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ :=
  ∫ u in Ioc (0:ℝ) 1, logLowIntegrand d χ h L hL η u

private theorem logLowIntegrand_nonneg (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) :
    0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] logLowIntegrand d χ h L hL η :=
  ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => mul_nonneg (inv_nonneg.mpr hu.1.le)
    (Riesz.Analysis.gaussian_signed_quadratic_nonneg u hu.1 _)

private theorem logLowIntegrand_measurable (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : Measurable (logLowIntegrand d χ h L hL η) :=
  measurable_id.inv.mul ((((gaussian_pair_scale_stronglyMeasurable d _ _).sub
    (gaussian_pair_scale_stronglyMeasurable d _ _)).sub
      (gaussian_pair_scale_stronglyMeasurable d _ _)).add
        (gaussian_pair_scale_stronglyMeasurable d _ _)).measurable

theorem logLowEnergy_eq (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) :
    logLowEnergy d χ h L hL η = (logLowNN d χ h L hL η).toReal :=
  integral_eq_lintegral_of_nonneg_ae (logLowIntegrand_nonneg _ _ _ _ _ _)
    (logLowIntegrand_measurable _ _ _ _ _ _).aestronglyMeasurable

private theorem logSpectrum_head_mass (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    (∫⁻ k, angularMellinKernel d 0 k ∂logSpectrum d P hP hW) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) *
        ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u := by
  let ρ := logSpectrum d P hP hW
  calc
    _ = ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ *
        ∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂ρ := by
      unfold angularMellinKernel
      rw [lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioc (0:ℝ) 1))
        (f := fun k u => ENNReal.ofReal (u ^ ((0:ℝ)/2-1)) * ENNReal.ofReal (originalHeatGaussian d u k))
        ((measurable_angularHeadBaseNN d 0).comp measurable_swap).aemeasurable]
      simp only [zero_div, zero_sub, Real.rpow_neg_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (((2*Real.pi)^d)⁻¹) *
        (ENNReal.ofReal u⁻¹ * gaussianRemainder d P u) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [show (∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂ρ) =
        _ from log_spectrum_heat_head d P hP hW hu, mul_left_comm]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem logLowEnergy_finite (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (hm : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) :
    (∀ᵐ η ∂countingLawOfSimple d P, IntegrableOn (logLowIntegrand d χ h L hL η) (Ioc 0 1)) ∧
    Integrable (logLowEnergy d χ h L hL) (countingLawOfSimple d P) ∧
    (∫ η, logLowEnergy d χ h L hL η ∂countingLawOfSimple d P) =
      L^d * ∫ k, logNeutralHeadProfile d χ h L (-k) ∂logSpectrum d P hP hW := by
  obtain ⟨G,hG,hbound⟩ := logNeutralHeadProfile_dominated_of_norm_map d hd P hP hW χ h hχsm hhsm hm
    (fun k => -k) norm_neg
  have hmeas := (measurable_logNeutralHeadProfile d χ h L).comp measurable_neg
  have hint : Integrable (fun k => logNeutralHeadProfile d χ h L (-k)) (logSpectrum d P hP hW) := hG.mono' hmeas.aestronglyMeasurable (hbound L hL)
  have hnn : 0 ≤ᵐ[logSpectrum d P hP hW] (fun k => logNeutralHeadProfile d χ h L (-k)) :=
    Eventually.of_forall fun k => logNeutralHeadProfile_nonneg _ _ _ _ _
  have heq := logLowNN_expectation d (by omega) P hP hW χ h hχ hh hm L hL
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at heq
  have hfin := heq.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hme : AEMeasurable (logLowNN d χ h L hL) (countingLawOfSimple d P) := (measurable_logLowNN d (by omega) χ h hχ hh L hL).aemeasurable
  have hae := ae_lt_top' hme hfin
  refine ⟨hae.mono fun η hη => (lintegral_ofReal_ne_top_iff_integrable
    (logLowIntegrand_measurable _ _ _ _ _ _).aestronglyMeasurable
    (logLowIntegrand_nonneg d χ h L hL η)).mp hη.ne, ?_, ?_⟩
  · simpa only [funext (logLowEnergy_eq d χ h L hL)] using integrable_toReal_of_lintegral_ne_top hme hfin
  · simp only [logLowEnergy_eq, integral_toReal hme hae, heq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_pos hL d).le, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

theorem logLowEnergy_tendsto (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (hm : (∫ x, h x) = 1)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLinf : Tendsto L atTop atTop) :
    Tendsto (fun n => ((L n)^d)⁻¹ * ∫ η, logLowEnergy d χ h (L n) (hL n) η ∂countingLawOfSimple d P)
      atTop (𝓝 ((∫ x : Rd d, (χ x)^2) *
        (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u).toReal)) := by
  let A : ℝ := (2*Real.pi)^d
  have hA : 0 < A := pow_pos (by positivity) d
  let Vχ := ∫ x : Rd d, (χ x)^2
  let ρ := logSpectrum d P hP hW
  obtain ⟨G,hG,hbound⟩ := logNeutralHeadProfile_dominated_of_norm_map d hd P hP hW χ h hχsm hhsm hm
    (fun k => -k) norm_neg
  have hdom : Tendsto (fun n => ∫ k, logNeutralHeadProfile d χ h (L n) (-k) ∂ρ)
      atTop (𝓝 (∫ k, angularMellinReal d 0 k * (A * Vχ) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun n => ((measurable_logNeutralHeadProfile d χ h (L n)).comp measurable_neg).aestronglyMeasurable)
      hG (fun n => hbound _ (hL n)) ?_
    filter_upwards [log_spectrum_ae_ne_zero (by omega : 0 < d) P hP hW] with k hk
    simpa only [angularMellinReal, angularMellinKernel, originalHeatGaussian, norm_neg] using
      logNeutralHeadProfile_tendsto d (by omega) χ h hχsm hhsm hm L hL hLinf (-k) (neg_ne_zero.mpr hk)
  have hik : (∫ k, angularMellinReal d 0 k ∂ρ) = A⁻¹ *
      (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u).toReal := by
    change (∫ k, (angularMellinKernel d 0 k).toReal ∂ρ) = _
    rw [integral_toReal (measurable_angularMellinKernel d 0).aemeasurable
      (ae_lt_top (measurable_angularMellinKernel d 0) (log_spectrum_head_finite d P hP hW)),
      logSpectrum_head_mass d P hP hW, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hA.le)]
  rw [integral_mul_const, hik] at hdom
  convert hdom using 1
  · funext n
    rw [(logLowEnergy_finite d hd P hP hW χ h hχsm hhsm hχ hh hm (L n) (hL n)).2.2,
      inv_mul_cancel_left₀ (pow_pos (hL n) d).ne']
  · congr 1
    dsimp only [Vχ]
    field_simp [hA.ne']



end SphericalRiesz.Localization
