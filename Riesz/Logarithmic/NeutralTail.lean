import Riesz.Logarithmic.ClosePairs
import Riesz.Logarithmic.Localization

/-! The high-frequency perturbation from the mass correction is controlled by
the spatial L¹ mass of the high-frequency Gaussian kernel. -/

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Geometry Riesz.Asymptotics
open scoped ENNReal Topology Classical CompactlySupported

namespace SphericalRiesz.Localization
open Riesz.Stationary

def highLogKernel (d : ℕ) (x y : Rd d) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u *
    ENNReal.ofReal (Real.exp (-(u * ‖y-x‖^2)))

def highLogKernelMass (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * ENNReal.ofReal (B d u)

theorem highLogKernelMass_ne_top (d : ℕ) (hd : 0 < d) : highLogKernelMass d ≠ ∞ :=
  positiveTailBackground_lintegral_ne_top d 0 (Nat.cast_pos.mpr hd)

theorem highLogKernel_lintegral_volume (d : ℕ) (x : Rd d) :
    (∫⁻ y, highLogKernel d x y ∂volume) = highLogKernelMass d := by
  let K : ℝ → Rd d → ℝ≥0∞ := fun u y => positiveTailWeight 0 u *
    ENNReal.ofReal (Real.exp (-(u * ‖y-x‖^2)))
  have hm : Measurable (Function.uncurry K) :=
    ((measurable_positiveTailWeight 0).comp measurable_fst).mul
      ((measurable_fst.mul ((measurable_snd.sub_const x).norm.pow_const 2)).neg.exp.ennreal_ofReal)
  refine (lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (1:ℝ))) (ν := volume)
    (f := K) hm.aemeasurable).symm.trans ?_
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change (∫⁻ y, K u y) = positiveTailWeight 0 u * ENNReal.ofReal (B d u)
  rw [← lintegral_gaussian_translate d u (zero_lt_one.trans hu) x]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- High-frequency energy between two positive measures. -/
def highLogCross (d : ℕ) (a b : Measure (Rd d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, highLogKernel d x y ∂b ∂a

theorem highLogCross_le (d : ℕ) (a b : Measure (Rd d)) (c : ℝ≥0∞)
    (hb : b ≤ c • volume) :
    highLogCross d a b ≤ a Set.univ * (c * highLogKernelMass d) := by
  have h (x : Rd d) : (∫⁻ y, highLogKernel d x y ∂b) ≤ c * highLogKernelMass d := by
    refine (lintegral_mono' hb (le_refl _)).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul, highLogKernel_lintegral_volume]
  exact (lintegral_mono (μ := a) h).trans_eq (by rw [lintegral_const, mul_comm])

theorem highLogCross_toReal_le (d : ℕ) (hd : 0 < d) (a b : Measure (Rd d))
    [IsFiniteMeasure a] (c : ℝ) (hc : 0 ≤ c) (hb : b ≤ ENNReal.ofReal c • volume) :
    (highLogCross d a b).toReal ≤ a.real Set.univ * (c * (highLogKernelMass d).toReal) := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (highLogKernelMass_ne_top d hd)))
      (highLogCross_le d a b (ENNReal.ofReal c) hb)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using h

/-- Renormalized high-frequency self-interactions cancel from the neutralization
difference. These three terms each contain a diffuse factor. -/
def highNeutralCorrection (d : ℕ) (a b h : Measure (Rd d)) (D : ℝ) : ℝ :=
  -2 * D * ((highLogCross d a h).toReal - (highLogCross d b h).toReal) +
    D^2 * (highLogCross d h h).toReal

theorem abs_highNeutralCorrection_le (d : ℕ) (hd : 0 < d) (a b h : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsProbabilityMeasure h]
    (c : ℝ) (hc : 0 ≤ c) (hh : h ≤ ENNReal.ofReal c • volume) (D : ℝ) :
    |highNeutralCorrection d a b h D| ≤
      (2 * |D| * (a.real Set.univ + b.real Set.univ) + D^2) *
        (c * (highLogKernelMass d).toReal) := by
  let A := (highLogCross d a h).toReal
  let B := (highLogCross d b h).toReal
  let H := (highLogCross d h h).toReal
  let m := c * (highLogKernelMass d).toReal
  have hab : |A-B| ≤ (a.real Set.univ + b.real Set.univ)*m := by
    refine (abs_sub A B).trans ?_
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg, add_mul]
    exact add_le_add (highLogCross_toReal_le d hd a h c hc hh)
      (highLogCross_toReal_le d hd b h c hc hh)
  have hh' : H ≤ m := by
    simpa only [H, m, probReal_univ, one_mul] using highLogCross_toReal_le d hd h h c hc hh
  calc
    _ ≤ |(-2)*D*(A-B)| + |D^2*H| := abs_add_le _ _
    _ = (2*|D|)*|A-B| + D^2*H := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg D), abs_of_nonneg (show 0 ≤ H from ENNReal.toReal_nonneg)]
      norm_num
    _ ≤ (2*|D|)*((a.real Set.univ + b.real Set.univ)*m) + D^2*m :=
      add_le_add (mul_le_mul_of_nonneg_left hab (by positivity))
        (mul_le_mul_of_nonneg_left hh' (sq_nonneg D))
    _ = _ := by dsimp only [m]; ring


theorem scaledCutoff_real_mass (d : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) :
    (cutoffMeasure d μ χ : Measure (Rd d)).real Set.univ = ∫ x, χ x ∂μ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using
    (integral_cutoffMeasure d μ χ hχ (fun _ => (1 : ℝ)))

def logCorrectionDensity (d : ℕ) (h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    C_c(Rd d, ℝ) := (L^d)⁻¹ • angularScaledCompactWindow d h L hL

theorem logCorrectionDensity_nonneg (d : ℕ) (h : C_c(Rd d, ℝ)) (hh : ∀ x, 0 ≤ h x)
    (L : ℝ) (hL : 0 < L) (x : Rd d) : 0 ≤ logCorrectionDensity d h L hL x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le d)) (hh _)

theorem logCorrectionDensity_measure_le (d : ℕ) (h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    (cutoffMeasure d volume (logCorrectionDensity d h L hL) : Measure (Rd d)) ≤
      ENNReal.ofReal ((L^d)⁻¹ * ‖h.toBoundedContinuousFunction‖) • volume := by
  rw [← withDensity_const]
  apply withDensity_mono
  exact Eventually.of_forall (fun x => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans (h.toBoundedContinuousFunction.norm_coe_le_norm
      (L⁻¹ • x))) (inv_nonneg.mpr (pow_nonneg hL.le d))))

theorem logCorrectionDensity_prob (d : ℕ) (h : C_c(Rd d, ℝ)) (hh : ∀ x, 0 ≤ h x)
    (hunit : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (cutoffMeasure d volume (logCorrectionDensity d h L hL) : Measure (Rd d)) := by
  let ν : Measure (Rd d) := cutoffMeasure d volume (logCorrectionDensity d h L hL)
  have he : ν.real Set.univ = 1 := by
    rw [show ν.real Set.univ = _ from scaledCutoff_real_mass d volume _ (logCorrectionDensity_nonneg d h hh L hL)]
    change (∫ x : Rd d, (L^d)⁻¹ * h (L⁻¹ • x)) = 1
    rw [integral_const_mul]
    have hs : (∫ x : Rd d, h (L⁻¹ • x)) = L^d * ∫ x, h x := by
      simpa only [Rd, finrank_euclideanSpace_fin, smul_eq_mul] using
        Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Rd d)) h hL.le
    rw [hs, hunit, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hL.ne')]
  constructor
  change ν Set.univ = 1
  calc
    _ = ENNReal.ofReal (ν.real Set.univ) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ = 1 := by rw [he, ENNReal.ofReal_one]

theorem log_scaled_window_integral (d : ℕ) (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    (∫ x, angularScaledCompactWindow d χ L hL x ∂volume) = L^d * ∫ x, χ x := by
  change (∫ x : Rd d, χ (L⁻¹ • x)) = _
  simpa only [Rd, finrank_euclideanSpace_fin, smul_eq_mul] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Rd d)) χ hL.le

def logWindowDiscrepancy (d : ℕ) (χ : C_c(Rd d, ℝ)) (L : ℝ)
    (η : CountingConfiguration d) : ℝ :=
  (∫ x, χ (L⁻¹ • x) ∂η.val) - ∫ x, χ (L⁻¹ • x) ∂volume

def actualHighNeutralCorrection (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (L : ℝ) (hL : 0 < L) (η : CountingConfiguration d) : ℝ :=
  highNeutralCorrection d (cutoffMeasure d η.val (angularScaledCompactWindow d χ L hL))
    (cutoffMeasure d volume (angularScaledCompactWindow d χ L hL))
    (cutoffMeasure d volume (logCorrectionDensity d h L hL))
    (logWindowDiscrepancy d χ L η)

private theorem quadratic_budget {v b D : ℝ} (hv : 1 ≤ v) (hb : 0 ≤ b) :
    2 * |D| * (D + v*b + v*b) + D^2 ≤ v*((3 + 4*b)*(D^2+1)) := by
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have h0 : |D| ≤ D^2+1 := by nlinarith [sq_abs D, sq_nonneg (|D|-1)]
  have h1 : D^2 ≤ v*(D^2+1) := by
    calc
      _ ≤ D^2+1 := by linarith
      _ ≤ v*(D^2+1) := le_mul_of_one_le_left (by positivity) hv
  nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self D) (abs_nonneg D),
    sq_abs D, h1, mul_le_mul_of_nonneg_left h0 (mul_nonneg hv0 hb)]

theorem actualHighNeutralCorrection_bound (d : ℕ) (hd : 0 < d)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hunit : (∫ x, h x) = 1) (L : ℝ) (hL : 1 ≤ L) (η : CountingConfiguration d) :
    |actualHighNeutralCorrection d χ h L (zero_lt_one.trans_le hL) η| ≤
      ((3+4*(∫ x, χ x)) * (‖h.toBoundedContinuousFunction‖ * (highLogKernelMass d).toReal)) *
        ((logWindowDiscrepancy d χ L η)^2 + 1) := by
  let hL0 := zero_lt_one.trans_le hL
  let φ := angularScaledCompactWindow d χ L hL0
  let ν : Measure (Rd d) := cutoffMeasure d volume (logCorrectionDensity d h L hL0)
  letI : IsProbabilityMeasure ν := logCorrectionDensity_prob d h hh hunit L hL0
  let D := logWindowDiscrepancy d χ L η
  let I := ∫ x, χ x
  have hν := logCorrectionDensity_measure_le d h L hL0
  have hp := abs_highNeutralCorrection_le d hd
    (cutoffMeasure d η.val φ) (cutoffMeasure d volume φ) ν
    ((L^d)⁻¹ * ‖h.toBoundedContinuousFunction‖) (by positivity) hν D
  have hφ := angularScaledCompactWindow_nonneg d χ hχ L hL0
  have ha : (cutoffMeasure d η.val φ : Measure (Rd d)).real Set.univ = D + L^d*I := by
    rw [scaledCutoff_real_mass d η.val φ hφ]
    change (∫ x, φ x ∂η.val) = ((∫ x, φ x ∂η.val) - ∫ x, φ x) + L^d*I
    rw [log_scaled_window_integral d χ L hL0]; ring
  rw [ha, scaledCutoff_real_mass d volume φ hφ, log_scaled_window_integral d χ L hL0] at hp
  refine hp.trans ?_
  have hq := quadratic_budget (D := D) (one_le_pow₀ hL (n := d)) (integral_nonneg (μ := volume) hχ)
  have hc : 0 ≤ (L^d)⁻¹ * ‖h.toBoundedContinuousFunction‖ * (highLogKernelMass d).toReal :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hL0.le _)) (norm_nonneg _)) ENNReal.toReal_nonneg
  refine (mul_le_mul_of_nonneg_right hq hc).trans_eq ?_
  dsimp only [I, D]
  field_simp [pow_ne_zero d hL0.ne']


theorem measurable_highLogKernel (d : ℕ) : Measurable (Function.uncurry (highLogKernel d)) := by
  let F : (Rd d × Rd d) × ℝ → ℝ≥0∞ := fun q => positiveTailWeight 0 q.2 *
    ENNReal.ofReal (Real.exp (-(q.2 * ‖q.1.2 - q.1.1‖^2)))
  have hF : Measurable F := ((measurable_positiveTailWeight 0).comp measurable_snd).mul
    ((measurable_snd.mul (((measurable_snd.comp measurable_fst).sub
      (measurable_fst.comp measurable_fst)).norm.pow_const 2)).neg.exp.ennreal_ofReal)
  exact hF.lintegral_prod_right'

theorem measurable_cutoff_highLogCross (d : ℕ) (φ : C_c(Rd d, ℝ))
    (ν : Measure (Rd d)) [SFinite ν] :
    Measurable (fun η : CountingConfiguration d => highLogCross d (cutoffMeasure d η.val φ) ν) := by
  let F := fun x : Rd d => ∫⁻ y, highLogKernel d x y ∂ν
  have hF : Measurable F := (measurable_highLogKernel d).lintegral_prod_right'
  have eqf (η : CountingConfiguration d) :
      highLogCross d (cutoffMeasure d η.val φ) ν = ∫⁻ x, ENNReal.ofReal (φ x) * F x ∂η.val :=
    lintegral_withDensity_eq_lintegral_mul η.val φ.continuous.measurable.ennreal_ofReal hF
  simp_rw [eqf]
  exact (Measure.measurable_lintegral (φ.continuous.measurable.ennreal_ofReal.mul hF)).comp
    measurable_subtype_coe

theorem measurable_actualHighNeutralCorrection (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (L : ℝ) (hL : 0 < L) : Measurable (actualHighNeutralCorrection d χ h L hL) := by
  let φ := angularScaledCompactWindow d χ L hL
  have hD : Measurable (logWindowDiscrepancy d χ L) :=
    (measurable_countingIntegral d φ).sub_const _
  let ν := cutoffMeasure d volume (logCorrectionDensity d h L hL)
  exact ((measurable_const.mul hD).mul
    ((measurable_cutoff_highLogCross d φ ν).ennreal_toReal.sub_const _)).add
      ((hD.pow_const 2).mul_const _)

theorem integrable_logWindowDiscrepancy_sq (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    Integrable (fun η => (logWindowDiscrepancy d χ L η)^2) (countingLawOfSimple d P) := by
  let φ := angularScaledCompactWindow d χ L hL
  let f : C_c(Rd d, ℂ) := ⟨⟨fun x => (φ x : ℂ), by fun_prop⟩,
    φ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) rfl⟩
  refine (negativeCompactTest_physical_variance d P hP f).1.congr (Eventually.of_forall (fun η => ?_))
  change Complex.normSq ((∫ x, (φ x : ℂ) ∂η.val) - (∫ x, (φ x : ℂ) ∂volume)) = _
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.normSq_ofReal, ← pow_two]
  rfl

theorem integral_abs_actualHighNeutralCorrection_le (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hunit : (∫ x, h x) = 1) (L : ℝ) (hL : 1 ≤ L) :
    Integrable (actualHighNeutralCorrection d χ h L (zero_lt_one.trans_le hL)) (countingLawOfSimple d P) ∧
    (∫ η, |actualHighNeutralCorrection d χ h L (zero_lt_one.trans_le hL) η| ∂countingLawOfSimple d P) ≤
      ((3+4*(∫ x, χ x)) * (‖h.toBoundedContinuousFunction‖ * (highLogKernelMass d).toReal)) *
        (logWindowVariance d P χ L + 1) := by
  letI : IsProbabilityMeasure P := hP.1
  let C := ((3+4*(∫ x, χ x)) * (‖h.toBoundedContinuousFunction‖ * (highLogKernelMass d).toReal))
  let D := logWindowDiscrepancy d χ L
  let E := actualHighNeutralCorrection d χ h L (zero_lt_one.trans_le hL)
  have hsq := integrable_logWindowDiscrepancy_sq d P hP χ L (zero_lt_one.trans_le hL)
  have hi : Integrable (fun η => C*(D η^2+1)) (countingLawOfSimple d P) :=
    (hsq.add (integrable_const (1:ℝ))).const_mul C
  have hbound : ∀ η, |E η| ≤ C*(D η^2+1) := actualHighNeutralCorrection_bound d hd χ h hχ hh hunit L hL
  have hE : Integrable E (countingLawOfSimple d P) := hi.mono'
    (measurable_actualHighNeutralCorrection d χ h L _).aestronglyMeasurable
    (Eventually.of_forall hbound)
  refine ⟨hE, (integral_mono hE.abs hi hbound).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hsq (integrable_const (1:ℝ)), integral_const, probReal_univ, one_smul]
  rfl

open scoped ContDiff in
/-- For the actual stationary law, the high-frequency correction divided by the volume
converges to zero in L¹ along the full dyadic sequence. -/
theorem actualHighNeutralCorrection_dyadic (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hχsm : ContDiff ℝ ∞ χ) (hunit : (∫ x, h x) = 1) :
    Tendsto (fun j : ℕ =>
      (∫ η, |actualHighNeutralCorrection d χ h ((2:ℝ)^j) (pow_pos (by norm_num) j) η|
        ∂countingLawOfSimple d P) / ((2:ℝ)^j)^d) atTop (𝓝 0) := by
  let C := ((3+4*(∫ x, χ x)) * (‖h.toBoundedContinuousFunction‖ * (highLogKernelMass d).toReal))
  have hpow : Tendsto (fun j : ℕ => ((2:ℝ)^j)^d) atTop atTop :=
    (Filter.tendsto_pow_atTop (by omega : d ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hsmall := (logWindowVariance_dyadic d hd P hP hW χ hχsm).1
  have hlim : Tendsto (fun j : ℕ => C*((logWindowVariance d P χ ((2:ℝ)^j) + 1) /
      ((2:ℝ)^j)^d)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_div, one_div, add_zero, mul_zero] using
      (hsmall.add (tendsto_inv_atTop_zero.comp hpow)).const_mul C
  apply squeeze_zero (fun _ => div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by positivity)) _ hlim
  intro j
  have hj : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have h := (integral_abs_actualHighNeutralCorrection_le d (by omega) P hP χ h hχ hh hunit _ hj).2
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h (show 0 ≤ ((2:ℝ)^j)^d by positivity)

end SphericalRiesz.Localization
