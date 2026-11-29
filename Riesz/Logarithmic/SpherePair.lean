import Riesz.PowerLimit
import Riesz.Logarithmic.Cube
import Riesz.Negative.SphericalEnergyComparison
import Riesz.Negative.SphericalResidual

noncomputable section

open MeasureTheory RieszShowcase Riesz.Geometry Riesz.Negative
open scoped ENNReal

namespace SphericalRiesz.LogSpherePair

theorem background_form (d : ℕ) (N R : ℝ) (hRN : R^d * omega d = (N : ℝ)) :
    (negativeSphericalBackground d R : Measure (Rd (d+1))) =
      (ENNReal.ofReal (N : ℝ)) • (Problem1.sigma d).map (fun y : SphericalRiesz.Sphere d => R • y.val) := by
  change (ENNReal.ofReal (R^d * omega d) • sphericalMeasure d).map _ = _
  rw [hRN, Measure.map_smul, sphericalMeasure, Measure.map_map (by fun_prop)
    (problem1SphereIsometryEquiv d).symm.continuous.measurable]
  rfl

private theorem log_unscaled (d : ℕ) (x y : SphericalRiesz.Sphere d) :
    LogCube.logKernel (d+1) x.val y.val = Problem1.kernel d 0 x y := by
  rw [← kernel_eq_problem1]
  by_cases h : ‖x.val-y.val‖ = 0 <;> simp [LogCube.logKernel, K, h]


private theorem log_scaled_ae (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (x : SphericalRiesz.Sphere d) :
    (fun y : SphericalRiesz.Sphere d => LogCube.logKernel (d+1) (R • x.val) (R • y.val))
      =ᵐ[Problem1.sigma d] (fun y => Problem1.kernel d 0 x y - Real.log R) := by
  letI : NullSingletonClass (Problem1.sigma d) := ⟨Problem1.sphere_atomless d hd⟩
  filter_upwards [(Problem1.sigma d).ae_ne x] with y hy
  have hn : ‖x.val-y.val‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hy (Subtype.ext h.symm))
  rw [← log_unscaled, LogCube.logKernel, LogCube.logKernel, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hR, Real.log_mul hR.ne' hn]
  ring

private theorem section_real (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * omega d = (N : ℝ)) (x : SphericalRiesz.Sphere d) :
    Integrable (LogCube.logKernel (d+1) (R • x.val))
      (negativeSphericalBackground d R : Measure (Rd (d+1))) ∧
    (∫ y, LogCube.logKernel (d+1) (R • x.val) y
      ∂(negativeSphericalBackground d R : Measure (Rd (d+1)))) =
      (N : ℝ) * (V d 0 - Real.log R) := by
  have hsd : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hunit := Problem1.kernel_section_integrable d hd 0 hsd x
  have hm : Measurable (LogCube.logKernel (d+1) (R • x.val)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg
  have ht : Measurable (fun y : SphericalRiesz.Sphere d => R • y.val) := by fun_prop
  have h := log_scaled_ae d hd R hR x
  rw [background_form d N R hRN]
  constructor
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).2
    exact (hunit.sub (integrable_const _)).congr h.symm
  · rw [integral_smul_measure, integral_map ht.aemeasurable hm.aestronglyMeasurable,
      integral_congr_ae h, integral_sub hunit (integrable_const _),
      Problem1.continuous_energy_center d hd 0 hsd x, ← continuous_eq_problem1 d 0 hd hsd]
    simp [smul_eq_mul, hN]


theorem section_on_unit (d N : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * omega d = (N : ℝ)) (x : SphericalRiesz.Sphere d) :
    Integrable (LogCube.logKernel (d+1) (R • x.val))
      (negativeSphericalBackground d R : Measure (Rd (d+1))) ∧
    (∫ y, LogCube.logKernel (d+1) (R • x.val) y
      ∂(negativeSphericalBackground d R : Measure (Rd (d+1)))) =
      (N : ℝ) * (V d 0 - Real.log R) :=
  section_real d N (Nat.cast_nonneg N) hd R hR hRN x

private theorem section_of_norm_real (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hd : 2 ≤ d) (R : ℝ)
    (hR : 0 < R) (hRN : R^d * omega d = N) (z : Rd (d+1)) (hz : ‖z‖ = R) :
    Integrable (LogCube.logKernel (d+1) z) (negativeSphericalBackground d R : Measure _) ∧
    (∫ y, LogCube.logKernel (d+1) z y ∂(negativeSphericalBackground d R : Measure _)) =
      N * (V d 0 - Real.log R) := by
  let x : SphericalRiesz.Sphere d := ⟨R⁻¹ • z, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      hz, inv_mul_cancel₀ hR.ne']⟩
  simpa only [x, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using section_real d N hN hd R hR hRN x

theorem section_of_norm (d N : ℕ) (hd : 2 ≤ d) (R : ℝ)
    (hR : 0 < R) (hRN : R^d * omega d = (N : ℝ)) (z : Rd (d+1)) (hz : ‖z‖ = R) :
    Integrable (LogCube.logKernel (d+1) z) (negativeSphericalBackground d R : Measure _) ∧
    (∫ y, LogCube.logKernel (d+1) z y ∂(negativeSphericalBackground d R : Measure _)) =
      (N : ℝ) * (V d 0 - Real.log R) :=
  section_of_norm_real d N (Nat.cast_nonneg N) hd R hR hRN z hz

theorem norm_ae (d : ℕ) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ z ∂(negativeSphericalBackground d R : Measure (Rd (d+1))), ‖z‖ = R := by
  change ∀ᵐ z ∂Measure.map (fun y : RieszShowcase.Sphere d => R • y.val) _, _
  apply ae_map_iff (by fun_prop) (measurableSet_eq_fun measurable_norm measurable_const) |>.2
  exact .of_forall fun y => by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hR, y.property]


private theorem prod_left_real (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hd : 2 ≤ d) (R : ℝ)
    (hR : 0 < R) (hRN : R^d * omega d = N) (μ : Measure (Rd (d+1))) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ = R) :
    Integrable (fun p : Rd (d+1) × Rd (d+1) => LogCube.logKernel (d+1) p.1 p.2)
      (μ.prod (negativeSphericalBackground d R : Measure _)) := by
  let ν : Measure (Rd (d+1)) := negativeSphericalBackground d R
  have hm : StronglyMeasurable (fun p : Rd (d+1) × Rd (d+1) => LogCube.logKernel (d+1) p.1 p.2) :=
    ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg).stronglyMeasurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨hμ.mono fun z hz => (section_of_norm_real d N hN hd R hR hRN z hz).1, ?_⟩
  apply (integrable_const (μ := μ) (N * (V d 0 - Real.log R) + ν.real Set.univ * (4*R))).mono'
    hm.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hμ] with z hz
  obtain ⟨hi, hv⟩ := section_of_norm_real d N hN hd R hR hRN z hz
  change ‖∫ y, ‖LogCube.logKernel (d+1) z y‖ ∂ν‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hh : ∀ᵐ y ∂ν, ‖LogCube.logKernel (d+1) z y‖ ≤ LogCube.logKernel (d+1) z y + 4*R := by
    filter_upwards [norm_ae d R hR] with y hy
    have hb := (Real.log_le_self (norm_nonneg (z-y))).trans (norm_sub_le z y)
    rw [hz, hy] at hb
    rw [LogCube.logKernel, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ∫ y, LogCube.logKernel (d+1) z y + 4*R ∂ν :=
      integral_mono_ae hi.norm (hi.add (integrable_const _)) hh
    _ = _ := by rw [integral_add hi (integrable_const _), hv, integral_const, smul_eq_mul]

theorem prod_integrable_left (d N : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * omega d = (N : ℝ)) (μ : Measure (Rd (d+1))) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ = R) :
    Integrable (fun p : Rd (d+1) × Rd (d+1) => LogCube.logKernel (d+1) p.1 p.2)
      (μ.prod (negativeSphericalBackground d R : Measure _)) :=
  prod_left_real d N (Nat.cast_nonneg N) hd R hR hRN μ hμ

theorem prod_integrable (d N : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * omega d = (N : ℝ)) :
    Integrable (fun p : Rd (d+1) × Rd (d+1) => LogCube.logKernel (d+1) p.1 p.2)
      ((negativeSphericalBackground d R : Measure _).prod (negativeSphericalBackground d R : Measure _)) :=
  prod_integrable_left d N hd R hR hRN _ (norm_ae d R hR)

theorem prod_value (d N : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * omega d = (N : ℝ)) :
    (∫ p : Rd (d+1) × Rd (d+1), LogCube.logKernel (d+1) p.1 p.2
      ∂(negativeSphericalBackground d R : Measure _).prod (negativeSphericalBackground d R : Measure _)) =
      (N : ℝ)^2 * (V d 0 - Real.log R) := by
  rw [integral_prod _ (prod_integrable d N hd R hR hRN), integral_congr_ae
    ((norm_ae d R hR).mono fun z hz => (section_of_norm d N hd R hR hRN z hz).2),
    integral_const, Measure.real, negativeSphericalBackground_mass d N R hRN]
  simp [smul_eq_mul, pow_two, mul_assoc]


theorem residual_le (d : ℕ) (R : ℝ) (S : Set (RieszShowcase.Sphere d)) :
    (residualPhysicalBackground d R S : Measure (Rd (d+1))) ≤ (negativeSphericalBackground d R : Measure (Rd (d+1))) := by
  apply Measure.map_mono _ (continuous_subtype_val.measurable.const_smul R)
  gcongr
  exact Measure.restrict_le_self

theorem residualPhysicalBackground_log_integrable (d : ℕ) (hd : 2 ≤ d) (R : ℝ)
    (hR : 0 < R) (S : Set (RieszShowcase.Sphere d)) :
    Integrable (fun z : Rd (d+1) × Rd (d+1) => -Real.log ‖z.1-z.2‖)
      ((residualPhysicalBackground d R S : Measure _).prod (residualPhysicalBackground d R S : Measure _)) := by
  have h := prod_left_real d (R^d * omega d)
    (mul_nonneg (pow_nonneg hR.le _) (Riesz.Asymptotics.omega_pos d).le) hd R hR rfl _
    (norm_ae d R hR)
  exact h.mono_measure (Measure.prod_mono (residual_le d R S) (residual_le d R S))




end SphericalRiesz.LogSpherePair
