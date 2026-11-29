import Riesz.Logarithmic.Grid
import Riesz.Analysis.NegativeGaussian

/-! A neutral finite measure may contain atoms. Its removed logarithmic
self-interaction is measured by the mass of the diagonal of its product. -/
noncomputable section
open MeasureTheory Filter Set RieszShowcase Riesz.Analysis SphericalRiesz.LogCube
open scoped ENNReal

namespace SphericalRiesz.Neutral

def diagMass (d : ℕ) (μ ν : Measure (Rd d)) : ℝ :=
  (μ.prod ν).real {p | ‖p.1 - p.2‖ = 0}

private def moment (d : ℕ) (μ ν : Measure (Rd d)) (t : ℝ) : ℝ :=
  ∫ p : Rd d × Rd d, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂μ.prod ν

private def correctedMoment (d : ℕ) (μ ν : Measure (Rd d)) (t : ℝ) : ℝ :=
  (moment d μ ν t - μ.real univ * ν.real univ * Real.exp (-t) -
    diagMass d μ ν * (1 - Real.exp (-t))) / t

private theorem integrated_moment (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (hi : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν)) :
    IntegrableOn (correctedMoment d μ ν) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), correctedMoment d μ ν t) =
        2 * ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂μ.prod ν := by
  let r := fun p : Rd d × Rd d => ‖p.1-p.2‖
  have hr : Measurable r := (measurable_fst.sub measurable_snd).norm
  have h := logHeat_integral_measure (μ.prod ν) r hr (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa [logKernel, r] using hi.neg)
  let D := {p : Rd d × Rd d | r p = 0}
  have hD : MeasurableSet D := measurableSet_eq_fun hr measurable_const
  have heq : (fun t => ∫ p, logHeat (r p) t ∂μ.prod ν) =ᵐ[volume.restrict (Ioi 0)]
      correctedMoment d μ ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    let c := Real.exp (-t)
    have hdensity (p : Rd d × Rd d) : logHeat (r p) t =
        (Real.exp (-t * r p ^ 2) - c - D.indicator (fun _ => 1-c) p) / t := by
      by_cases hp : r p = 0
      · simp [logHeat, hp, D, c]
      · simp [logHeat, hp, D, c]
    simp_rw [hdensity]
    have hgauss := integrable_gaussian_prod_measure t ht.le μ ν
    have hconst : Integrable (fun _ : Rd d × Rd d => c) (μ.prod ν) := integrable_const _
    have hdif : Integrable (fun p => Real.exp (-t * r p ^ 2) - c) (μ.prod ν) := hgauss.sub hconst
    have hg : Integrable (fun p => Real.exp (-t * r p ^ 2)) (μ.prod ν) := hgauss
    rw [integral_div, integral_sub hdif ((integrable_const (1-c)).indicator hD),
      integral_sub hg hconst, integral_const, smul_eq_mul, integral_indicator hD,
      setIntegral_const, smul_eq_mul]
    simp only [correctedMoment, moment, diagMass, D, r, measureReal_def, ← univ_prod_univ,
      Measure.prod_prod, ENNReal.toReal_mul, c]
  exact ⟨h.1.congr heq, (integral_congr_ae heq.symm).trans h.2⟩

def signedDiagMass (d : ℕ) (μ ν : Measure (Rd d)) : ℝ :=
  diagMass d μ μ - 2 * diagMass d μ ν + diagMass d ν ν

def neutralProfile (d : ℕ) (μ ν : Measure (Rd d)) (t : ℝ) : ℝ :=
  (differenceKernelQuadratic (fun x y : Rd d => Real.exp (-t * ‖x-y‖^2)) μ ν -
    signedDiagMass d μ ν * (1 - Real.exp (-t))) / t

/-- Intrinsic diagonal cancellation for an arbitrary neutral pair of finite measures. -/
theorem neutral_frullani (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hequal : μ.real univ = ν.real univ)
    (haa : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod μ))
    (hab : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν))
    (hbb : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (ν.prod ν)) :
    IntegrableOn (neutralProfile d μ ν) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), neutralProfile d μ ν t) = 2 * differenceKernelQuadratic (logKernel d) μ ν := by
  obtain ⟨ha, hA⟩ := integrated_moment d μ μ haa
  obtain ⟨hb, hB⟩ := integrated_moment d μ ν hab
  obtain ⟨hc, hC⟩ := integrated_moment d ν ν hbb
  have h : neutralProfile d μ ν =
      fun t => correctedMoment d μ μ t - 2 * correctedMoment d μ ν t + correctedMoment d ν ν t := by
    funext t
    simp only [neutralProfile, differenceKernelQuadratic, signedDiagMass, correctedMoment,
      moment, hequal]
    ring
  rw [h]
  have hi : IntegrableOn (fun t => correctedMoment d μ μ t - 2 * correctedMoment d μ ν t) (Ioi 0) :=
    ha.sub (hb.const_mul 2)
  refine ⟨hi.add hc, ?_⟩
  rw [integral_add hi hc, integral_sub ha (hb.const_mul 2), integral_const_mul, hA, hB, hC,
    differenceKernelQuadratic]
  ring

private theorem diagMass_zero (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass ν] : diagMass d μ ν = 0 := by
  have h : ∀ᵐ p : Rd d × Rd d ∂μ.prod ν, ‖p.1-p.2‖ ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq (continuous_fst.sub continuous_snd).norm
      continuous_const).measurableSet.compl).mpr
    refine Eventually.of_forall fun x => ?_
    have hn : ∀ᵐ y ∂ν, y ≠ x := by rw [ae_iff]; simp
    exact hn.mono fun y hy => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
  simpa [diagMass, measureReal_def, ae_iff] using congrArg ENNReal.toReal (ae_iff.mp h)

private theorem diagMass_le_moment (d : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasure μ]
    (t : ℝ) (ht : 0 < t) : diagMass d μ μ ≤ moment d μ μ t := by
  let D := {p : Rd d × Rd d | ‖p.1-p.2‖ = 0}
  have hm : MeasurableSet D := measurableSet_eq_fun (measurable_fst.sub measurable_snd).norm measurable_const
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) (μ.prod μ) :=
    (integrable_const _).indicator hm
  have hb := integral_mono hi (integrable_gaussian_prod_measure t ht.le μ μ)
    (show ∀ p : Rd d × Rd d, D.indicator (fun _ => (1:ℝ)) p ≤ Real.exp (-t * ‖p.1-p.2‖^2) from
      fun p => by
        by_cases hp : p ∈ D
        · simp [Set.indicator_of_mem hp, (show ‖p.1-p.2‖ = 0 from hp)]
        · simp [Set.indicator_of_notMem hp, Real.exp_nonneg])
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one] at hb
  exact hb

private theorem mixed_moment_le (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (C : ℝ) (hC : 0 ≤ C) (hν : ν ≤ ENNReal.ofReal C • volume)
    (t : ℝ) (ht : 0 < t) : moment d μ ν t ≤ μ.real univ * (C * B d t) := by
  have hsection (x : Rd d) : ∫ y, Real.exp (-t * ‖x-y‖^2) ∂ν ≤ C * B d t := by
    have hv : (∫ y : Rd d, Real.exp (-t * ‖x-y‖^2)) = B d t := by
      simp_rw [norm_sub_rev x]
      rw [integral_sub_right_eq_self (fun y : Rd d => Real.exp (-t * ‖y‖^2)) x,
        GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
      simp only [B, Rd, finrank_euclideanSpace_fin]
    have hi := Integrable.of_integral_ne_zero
      (hv.trans_ne (Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _).ne')
    have h := integral_mono_measure hν (ae_of_all _ (fun _ => (Real.exp_pos _).le))
      (hi.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hC, hv] using h
  have hi := integrable_gaussian_prod_measure t ht.le μ ν
  rw [moment, integral_prod _ hi]
  simpa only [integral_const, smul_eq_mul] using integral_mono hi.integral_prod_left
    (integrable_const (C * B d t)) hsection

private def neutralEnvelope (d : ℕ) (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t +
    (Ioi (1 : ℝ)).indicator (fun u => B d u / u) t

private theorem envelope_integrable (d : ℕ) (hd : 0 < d) :
    Integrable (neutralEnvelope d) volume := by
  have hhead : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0:ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have htail : IntegrableOn (fun u => B d u / u) (Ioi (1:ℝ)) := by
    have h := (integrableOn_Ioi_rpow_of_lt
      (by linarith [show (0:ℝ) < d by exact_mod_cast hd] : -((d:ℝ)/2)-1 < -1)
      (show 0 < (1:ℝ) by norm_num)).const_mul (Real.pi ^ ((d:ℝ)/2))
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) => ?_)
    have hu' : 0 < u := zero_lt_one.trans hu
    change Real.pi ^ ((d:ℝ)/2) * u^(-((d:ℝ)/2)-1) = B d u / u
    rw [B, Real.div_rpow Real.pi_pos.le hu'.le, Real.rpow_sub hu', Real.rpow_neg hu'.le, Real.rpow_one]
    ring
  exact (hhead.integrable_indicator measurableSet_Ioc).add (htail.integrable_indicator measurableSet_Ioi)

private theorem neutralProfile_lower (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass ν] (C : ℝ) (hC : 0 ≤ C)
    (hν : ν ≤ ENNReal.ofReal C • volume) (t : ℝ) (ht : 0 < t) :
    -(diagMass d μ μ + 2 * μ.real univ * C) * neutralEnvelope d t ≤ neutralProfile d μ ν t := by
  have hA : 0 ≤ diagMass d μ μ := ENNReal.toReal_nonneg
  have hM : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hB : 0 ≤ B d t := Real.rpow_nonneg (div_nonneg Real.pi_pos.le ht.le) _
  have hcost : 0 ≤ 2 * μ.real univ * C := by positivity
  rw [neutralProfile, signedDiagMass, diagMass_zero d μ ν, diagMass_zero d ν ν, mul_zero, sub_zero, add_zero,
    neutralEnvelope]
  by_cases hh : t ≤ 1
  · rw [Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,hh⟩),
      Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr hh), add_zero, mul_one,
      le_div_iff₀ ht]
    have hg := gaussian_quadratic_nonneg t ht μ ν
    change 0 ≤ differenceKernelQuadratic (fun x y : Rd d => Real.exp (-t * ‖x-y‖^2)) μ ν at hg
    have hlin : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    nlinarith only [hg, mul_le_mul_of_nonneg_left hlin hA, mul_nonneg hcost ht.le]
  · have hh' : 1 < t := lt_of_not_ge hh
    rw [Set.indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h => hh h.2),
      Set.indicator_of_mem (show t ∈ Ioi (1:ℝ) from hh'), zero_add, ← mul_div_assoc,
      div_le_div_iff_of_pos_right ht]
    change _ ≤ moment d μ μ t - 2 * moment d μ ν t + moment d ν ν t -
      diagMass d μ μ * (1-Real.exp (-t))
    have hdiag := diagMass_le_moment d μ t ht
    have hmix := mixed_moment_le d μ ν C hC hν t ht
    have hpos : 0 ≤ moment d ν ν t := integral_nonneg fun _ => Real.exp_nonneg _
    nlinarith only [hdiag, hmix, hpos, mul_nonneg hA (Real.exp_nonneg (-t)), mul_nonneg hA hB]

/-- Stability with a dimension-only constant for the zero-diagonal logarithmic energy. -/
theorem neutral_log_lower (d : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      [NullSingletonClass ν] (C : ℝ), 0 ≤ C → ν ≤ ENNReal.ofReal C • volume →
      μ.real univ = ν.real univ →
      Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod μ) →
      Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν) →
      Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (ν.prod ν) →
      -K * (diagMass d μ μ + μ.real univ * C) ≤ differenceKernelQuadratic (logKernel d) μ ν := by
  let K := ∫ t in Ioi (0:ℝ), neutralEnvelope d t
  have hK : 0 ≤ K := integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
    unfold neutralEnvelope
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) u)
      (Set.indicator_nonneg (fun v (hv : 1 < v) => div_nonneg
        (Real.rpow_nonneg (div_nonneg Real.pi_pos.le (zero_le_one.trans hv.le)) _) (zero_le_one.trans hv.le)) u))
  refine ⟨K, hK, ?_⟩
  intro μ ν _ _ _ C hC hν hequal haa hab hbb
  obtain ⟨hi, he⟩ := neutral_frullani d μ ν hequal haa hab hbb
  have hb := integral_mono_ae ((envelope_integrable d hd).integrableOn.const_mul
    (-(diagMass d μ μ + 2 * μ.real univ * C))) hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => neutralProfile_lower d μ ν C hC hν t ht)
  rw [integral_const_mul, he] at hb
  change -(diagMass d μ μ + 2*μ.real univ*C)*K ≤ _ at hb
  nlinarith only [hb, mul_nonneg hK (show 0 ≤ diagMass d μ μ from ENNReal.toReal_nonneg)]

end SphericalRiesz.Neutral
