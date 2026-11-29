import Riesz.Logarithmic.NeutralTail

/-! Absolute integrability and large-window limit for the high-frequency part of the
neutralized logarithmic Gaussian energy. -/
noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Stationary Riesz.Asymptotics
open scoped ENNReal Topology Classical CompactlySupported
namespace SphericalRiesz.Localization

def highWindowKernel (d : ℕ) (φ : C_c(Rd d, ℝ)) (p : Rd d × Rd d) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (1:ℝ), positiveTailWeight 0 u * compactGaussianWindowKernel d φ u p

private theorem jointK (d : ℕ) (φ : C_c(Rd d, ℝ)) :
    Measurable (fun z : ℝ × (Rd d × Rd d) =>
      positiveTailWeight 0 z.1 * compactGaussianWindowKernel d φ z.1 z.2) := by
  apply ((measurable_positiveTailWeight 0).comp measurable_fst).mul
  unfold compactGaussianWindowKernel
  fun_prop

theorem measurable_highWindowKernel (d : ℕ) (φ : C_c(Rd d, ℝ)) : Measurable (highWindowKernel d φ) :=
  (jointK d φ).lintegral_prod_left'

theorem integrated_window (d : ℕ) (Γ : Measure (Rd d × Rd d)) [SFinite Γ]
    (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    (ENNReal.ofReal (L^d))⁻¹ *
      (∫⁻ p, highWindowKernel d (angularScaledCompactWindow d χ L hL) p ∂Γ) =
      normalizedCompactGaussianWindowMass d 0 Γ χ L hL (Set.Ioi 1) := by
  let φ := angularScaledCompactWindow d χ L hL
  let k := compactGaussianWindowKernel d φ
  have h : (∫⁻ p, highWindowKernel d φ p ∂Γ) =
      ∫⁻ u in Set.Ioi (1:ℝ), positiveTailWeight 0 u * ∫⁻ p, k u p ∂Γ := by
    rw [show (∫⁻ p, highWindowKernel d φ p ∂Γ) =
      ∫⁻ u in Set.Ioi (1:ℝ), ∫⁻ p, positiveTailWeight 0 u * k u p ∂Γ from
      (lintegral_lintegral_swap (jointK d φ).aemeasurable).symm]
    exact lintegral_congr fun u => lintegral_const_mul _ (measurable_compactGaussianWindowKernel d φ u)
  rw [h, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (pow_pos hL d)).ne')]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

def offHigh (d : ℕ) (φ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, if x=y then 0 else highWindowKernel d φ (x,y) ∂η.val ∂η.val

def mixedHigh (d : ℕ) (φ : C_c(Rd d, ℝ)) (μ : Measure (Rd d)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, highWindowKernel d φ (x,y) ∂volume ∂μ

theorem high_averages (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (L : ℝ) (hL : 0 < L) :
    let φ := angularScaledCompactWindow d χ L hL
    let V := ENNReal.ofReal (L^d)
    (V⁻¹ * ∫⁻ η, offHigh d φ η ∂countingLawOfSimple d P) =
      originalPositiveHighUFactorialWindow d 0 P χ L ∧
    (V⁻¹ * ∫⁻ η : CountingConfiguration d, mixedHigh d φ η.val ∂countingLawOfSimple d P) =
      positiveHighUBackgroundWindow d 0 χ L ∧
    V⁻¹ * mixedHigh d φ volume = positiveHighUBackgroundWindow d 0 χ L := by
  let φ := angularScaledCompactWindow d χ L hL
  let V := ENNReal.ofReal (L^d)
  let k := highWindowKernel d φ
  have hk := measurable_highWindowKernel d φ
  have hoff := lintegral_expectedFactorialMeasure_eq_pair_lintegral d (countingLawOfSimple d P)
    (countingLawOfSimple_localSecond_of_admissible d P hP) (countingLawOfSimple_ae_simple_of_admissible d P hP) k hk
  have h1 := (integrated_window d (originalAdmissibleFactorialMeasure d P hP) χ L hL).trans
    (normalizedCompactGaussianWindowMass_tail_original d 0 P hP χ hχ L hL)
  have h2 := (integrated_window d ((volume : Measure (Rd d)).prod volume) χ L hL).trans
    (normalizedCompactGaussianWindowMass_tail_background d 0 χ L hL)
  have hm : (∫⁻ η : CountingConfiguration d, mixedHigh d φ η.val ∂countingLawOfSimple d P) =
      mixedHigh d φ volume := by
    unfold mixedHigh
    rw [← lintegral_map (Measure.measurable_lintegral hk.lintegral_prod_right') measurable_subtype_coe,
      countingLawOfSimple_map_val d P hP.2.1]
    exact originalAdmissible_mean_lintegral d P hP _ hk.lintegral_prod_right'
  have hb : V⁻¹ * mixedHigh d φ volume = positiveHighUBackgroundWindow d 0 χ L := by
    change V⁻¹ * ∫⁻ x, ∫⁻ y, highWindowKernel d φ (x,y) ∂volume ∂volume = _
    rw [← lintegral_prod _ hk.aemeasurable]
    exact h2
  exact ⟨(congrArg (V⁻¹ * ·) hoff.symm).trans h1, (congrArg (V⁻¹ * ·) hm).trans hb, hb⟩

private def wt (u : ℝ) := positiveTailWeight 0 u
private def tail := volume.restrict (Set.Ioi (1:ℝ))

/-- A time slice of a nonnegative spatial pair kernel. -/
def heatCross (d : ℕ) (μ ν : Measure (Rd d)) (G : ℝ → Rd d × Rd d → ℝ≥0∞) (u : ℝ) :=
  ∫⁻ x, ∫⁻ y, G u (x,y) ∂ν ∂μ

private theorem int_heatCross (d : ℕ) (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν]
    (G : ℝ → Rd d × Rd d → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    (∫⁻ u in Set.Ioi (1:ℝ), wt u * heatCross d μ ν G u) =
      ∫⁻ x, ∫⁻ y, ∫⁻ u in Set.Ioi (1:ℝ), wt u * G u (x,y) ∂volume ∂ν ∂μ := by
  have hm : Measurable (fun z : ℝ × (Rd d × Rd d) => wt z.1 * G z.1 z.2) :=
    ((measurable_positiveTailWeight 0).comp measurable_fst).mul hG
  have he (u : ℝ) : wt u * heatCross d μ ν G u =
      ∫⁻ p, wt u * G u p ∂μ.prod ν := by
    rw [lintegral_const_mul _ hG.of_uncurry_left, lintegral_prod _ hG.of_uncurry_left.aemeasurable]
    rfl
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_left'.aemeasurable]

private theorem high_toReal_integral (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfin : (∫⁻ u in Set.Ioi (1:ℝ), wt u * f u) ≠ ∞) :
    IntegrableOn (fun u => (f u).toReal / u) (Set.Ioi 1) ∧
      (∫ u in Set.Ioi (1:ℝ), (f u).toReal / u) =
        (∫⁻ u in Set.Ioi (1:ℝ), wt u * f u).toReal := by
  have hm := ((measurable_positiveTailWeight 0).mul hf).aemeasurable (μ := tail)
  have he : (fun u => (wt u * f u).toReal) =ᵐ[tail] (fun u => (f u).toReal / u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    simp [wt, positiveTailWeight, ENNReal.toReal_mul, Real.rpow_neg_one,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (zero_le_one.trans hu.le)), div_eq_mul_inv, mul_comm]
  exact ⟨(integrable_toReal_of_lintegral_ne_top hm hfin).congr he,
    (integral_congr_ae he.symm).trans (integral_toReal hm (ae_lt_top' hm hfin))⟩

private theorem measurable_cross (d : ℕ) (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν]
    (G : ℝ → Rd d × Rd d → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    Measurable (heatCross d μ ν G) := by
  convert hG.lintegral_prod_right' (ν := μ.prod ν) using 1
  funext u
  exact (lintegral_prod _ hG.of_uncurry_left.aemeasurable).symm

private theorem joint_unweighted (d : ℕ) (φ : C_c(Rd d, ℝ)) :
    Measurable (Function.uncurry (compactGaussianWindowKernel d φ)) := by
  unfold Function.uncurry compactGaussianWindowKernel
  fun_prop

def baseGauss (d : ℕ) (u : ℝ) (p : Rd d × Rd d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(u * ‖p.2-p.1‖^2)))

private theorem joint_base (d : ℕ) : Measurable (Function.uncurry (baseGauss d)) := by
  unfold Function.uncurry baseGauss
  fun_prop

theorem highCross_integral (d : ℕ) (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν]
    (hfin : highLogCross d μ ν ≠ ∞) :
    IntegrableOn (fun u => (heatCross d μ ν (baseGauss d) u).toReal / u) (Set.Ioi 1) ∧
      (∫ u in Set.Ioi (1:ℝ), (heatCross d μ ν (baseGauss d) u).toReal / u) =
        (highLogCross d μ ν).toReal := by
  have h : (∫⁻ u in Set.Ioi (1:ℝ), wt u * heatCross d μ ν (baseGauss d) u) = highLogCross d μ ν :=
    int_heatCross d μ ν (baseGauss d) (joint_base d)
  have ht := high_toReal_integral _ (measurable_cross d μ ν _ (joint_base d)) (h.trans_ne hfin)
  rwa [h] at ht

theorem mixedHigh_integral (d : ℕ) (μ : Measure (Rd d)) [SFinite μ] (φ : C_c(Rd d, ℝ))
    (hfin : mixedHigh d φ μ ≠ ∞) :
    IntegrableOn (fun u => (heatCross d μ volume (compactGaussianWindowKernel d φ) u).toReal / u) (Set.Ioi 1) ∧
      (∫ u in Set.Ioi (1:ℝ), (heatCross d μ volume (compactGaussianWindowKernel d φ) u).toReal / u) =
        (mixedHigh d φ μ).toReal := by
  have h : (∫⁻ u in Set.Ioi (1:ℝ), wt u * heatCross d μ volume (compactGaussianWindowKernel d φ) u) =
      mixedHigh d φ μ := int_heatCross d μ volume _ (joint_unweighted d φ)
  have ht := high_toReal_integral _ (measurable_cross d μ volume _ (joint_unweighted d φ)) (h.trans_ne hfin)
  rwa [h] at ht

theorem offHigh_integral (d : ℕ) (η : CountingConfiguration d) (φ : C_c(Rd d, ℝ))
    (hfin : offHigh d φ η ≠ ∞) :
    IntegrableOn (fun u => (heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) u).toReal / u) (Set.Ioi 1) ∧
      (∫ u in Set.Ioi (1:ℝ), (heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) u).toReal / u) =
        (offHigh d φ η).toReal := by
  have h : (∫⁻ u in Set.Ioi (1:ℝ), wt u * heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) u) =
      offHigh d φ η := by
    rw [int_heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) (measurable_offSiteGaussianWindowKernel_joint d φ)]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    by_cases h : x=y <;> simp [offSiteGaussianWindowKernel, h, highWindowKernel, wt]
  have ht := high_toReal_integral _ (measurable_cross d η.val η.val (offSiteGaussianWindowKernel d φ) (measurable_offSiteGaussianWindowKernel_joint d φ))
    (h.trans_ne hfin)
  rwa [h] at ht

theorem offHigh_measurable (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (φ : C_c(Rd d, ℝ)) : AEMeasurable (offHigh d φ) (countingLawOfSimple d P) := by
  let k := fun p : Rd d × Rd d => if p.1=p.2 then 0 else highWindowKernel d φ p
  have hm : Measurable k := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const (measurable_highWindowKernel d φ)
  have h := aemeasurable_pair_lintegral_of_simple d P hP.2.1 k hm
  rw [← countingLawOfSimple_map_val d P hP.2.1] at h
  exact h.comp_measurable measurable_subtype_coe

def highBaseEnergy (d : ℕ) (φ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) : ℝ :=
  (offHigh d φ η).toReal - 2*(mixedHigh d φ η.val).toReal + (mixedHigh d φ volume).toReal

theorem highBaseEnergy_expected (d : ℕ) (hd : 0 < d) (P : ConfigurationLaw d) (hP : Admissible d P)
    (hW : logStationaryMass d P ≠ ∞) (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (L : ℝ) (hL : 0 < L) :
    let φ := angularScaledCompactWindow d χ L hL
    let M := countingLawOfSimple d P
    (∀ᵐ η ∂M, offHigh d φ η ≠ ∞ ∧ mixedHigh d φ η.val ≠ ∞) ∧ mixedHigh d φ volume ≠ ∞ ∧
    Integrable (highBaseEnergy d φ) M ∧
      (∫ η, highBaseEnergy d φ η ∂M) / L^d =
      (originalPositiveHighUFactorialWindow d 0 P χ L).toReal -
        (positiveHighUBackgroundWindow d 0 χ L).toReal := by
  let φ := angularScaledCompactWindow d χ L hL
  let M := countingLawOfSimple d P
  letI : IsProbabilityMeasure P := hP.1
  have hA := high_averages d P hP χ hχ L hL
  obtain ⟨hf,hb⟩ := logHighU_windows_ne_top d hd P hP hW χ hχ L hL
  have hf' := (ENNReal.lt_top_of_mul_ne_top_right (hA.1.trans_ne hf) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ne
  have hm' := (ENNReal.lt_top_of_mul_ne_top_right (hA.2.1.trans_ne hb) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ne
  have hb' := (ENNReal.lt_top_of_mul_ne_top_right (hA.2.2.trans_ne hb) (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)).ne
  have hmo := offHigh_measurable d P hP φ
  have hmm : Measurable (fun η : CountingConfiguration d => mixedHigh d φ η.val) :=
    (Measure.measurable_lintegral (measurable_highWindowKernel d φ).lintegral_prod_right').comp measurable_subtype_coe
  have hmo' := ae_lt_top' hmo hf'
  have hmm' := ae_lt_top' hmm.aemeasurable hm'
  have hi := integrable_toReal_of_lintegral_ne_top hmo hf'
  have hj := integrable_toReal_of_lintegral_ne_top hmm.aemeasurable hm'
  have hsub : Integrable (fun η : CountingConfiguration d => (offHigh d φ η).toReal -
       2 * (mixedHigh d φ η.val).toReal) M := hi.sub (hj.const_mul 2)
  refine ⟨(hmo'.and hmm').mono (fun _ h => ⟨h.1.ne,h.2.ne⟩), hb', hsub.add (integrable_const _), ?_⟩
  change (∫ η, ((offHigh d φ η).toReal - 2 * (mixedHigh d φ η.val).toReal) +
    (mixedHigh d φ volume).toReal ∂M) / L^d = _
  rw [integral_add hsub (integrable_const _), integral_sub hi (hj.const_mul 2), integral_const_mul,
    integral_toReal hmo hmo', integral_toReal hmm.aemeasurable hmm', integral_const, probReal_univ, one_smul]
  have h1 := congrArg ENNReal.toReal hA.1
  have h2 := congrArg ENNReal.toReal hA.2.1
  have h3 := congrArg ENNReal.toReal hA.2.2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (pow_nonneg hL.le d)] at h1 h2 h3
  change _ = _ - _
  rw [← h1, ← h3, div_eq_inv_mul, mul_add, mul_sub, mul_left_comm _ (2:ℝ), h2, h3]
  ring

def highPhysicalExpansion (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) (η : CountingConfiguration d) : ℝ :=
  highBaseEnergy d (angularScaledCompactWindow d χ L hL) η + actualHighNeutralCorrection d χ h L hL η

open scoped ContDiff in
theorem highPhysicalExpansion_tendsto (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hχsm : ContDiff ℝ ∞ χ) (hunit : (∫ x, h x) = 1) :
    Tendsto (fun j : ℕ => (∫ η, highPhysicalExpansion d χ h ((2:ℝ)^j) (pow_pos (by norm_num) j) η
      ∂countingLawOfSimple d P) / ((2:ℝ)^j)^d) atTop
      (𝓝 (compactAnchorSquareMass d χ *
        ((∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * Q d P u).toReal -
          (highLogKernelMass d).toReal))) := by
  have hr := actualHighNeutralCorrection_dyadic d hd P hP hW χ h hχ hh hχsm hunit
  have hraw : logStationaryMass d P ≠ ⊤ := (log_W_ne_top_iff d P).mp hW
  have hbase := logHighU_centered_window_tendsto d (by omega) P hP hraw χ hχ
    (fun j : ℕ => (2:ℝ)^j) (fun j => pow_pos (by norm_num) j)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
  have hc : Tendsto (fun j : ℕ => (∫ η, actualHighNeutralCorrection d χ h ((2:ℝ)^j)
      (pow_pos (by norm_num) j) η ∂countingLawOfSimple d P) / ((2:ℝ)^j)^d) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hr
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ((2:ℝ)^j)^d)]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (by positivity)
  have hhlim := hbase.add hc
  rw [add_zero] at hhlim
  apply hhlim.congr (fun j => ?_)
  have hL : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num) 
  have hL' : 0 < (2:ℝ)^j := zero_lt_one.trans_le hL
  obtain ⟨_,_,hi,he⟩ := highBaseEnergy_expected d (by omega) P hP hraw χ hχ _ hL'
  have hi' := (integral_abs_actualHighNeutralCorrection_le d (by omega) P hP χ h hχ hh hunit _ hL).1
  unfold highPhysicalExpansion
  rw [integral_add hi hi', add_div, he]

end SphericalRiesz.Localization
