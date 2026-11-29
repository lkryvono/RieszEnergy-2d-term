import Riesz.Logarithmic.Localization
import Riesz.Logarithmic.FourierEnvelope
import Riesz.Stationary.NegativeLocalization

/-! The neutralized compact tests are reused from NegativeLocalization.
Here they are integrated over the logarithmic head of the heat parameter. -/
noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Stationary Set
open scoped ENNReal Topology ComplexConjugate CompactlySupported RealInnerProductSpace ContDiff
namespace SphericalRiesz.Localization

private def negativeR1Phase (d : ℕ) (v x : Rd d) : ℂ :=
  Complex.exp ((inner ℝ v x : ℂ) * Complex.I)

@[fun_prop] private theorem continuous_negativeR1Phase
    (d : ℕ) (v : Rd d) : Continuous (negativeR1Phase d v) := by
  unfold negativeR1Phase
  fun_prop

private def negativeR1CompactTest
    (d : ℕ) (χ h : C_c(Rd d, ℝ)) (v : Rd d) : C_c(Rd d, ℂ) :=
  ⟨⟨fun x => (χ x : ℂ) *
      (negativeR1Phase d v x - compactAngularAmplitude d h v), by fun_prop⟩,
    (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) rfl).mul_right⟩

private def negativeR1MassDiscrepancy
    (d : ℕ) (χ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) : ℝ :=
  (∫ x, χ x ∂η.val) - ∫ x, χ x ∂volume

private def negativeR1NeutralSigned
    (d : ℕ) (χ h : C_c(Rd d, ℝ)) (η : CountingConfiguration d) :
    SignedMeasure (Rd d) :=
  (cutoffMeasure d η.val χ : Measure (Rd d)).toSignedMeasure -
    (cutoffMeasure d volume χ : Measure (Rd d)).toSignedMeasure -
    negativeR1MassDiscrepancy d χ η •
      (cutoffMeasure d volume h : Measure (Rd d)).toSignedMeasure

private theorem negativeR1_cutoff_charFun
    (d : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasureOnCompacts μ]
    (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (v : Rd d) :
    charFun (cutoffMeasure d μ χ : Measure (Rd d)) v =
      ∫ x, (χ x : ℂ) * negativeR1Phase d v x ∂μ := by
  rw [charFun_apply]
  change (∫ x, Complex.exp ((inner ℝ x v : ℂ) * Complex.I)
    ∂μ.withDensity (fun y => ENNReal.ofReal (χ y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (μ := μ)
    (f := fun y : Rd d => ENNReal.ofReal (χ y))
    χ.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (fun x : Rd d => Complex.exp ((inner ℝ x v : ℂ) * Complex.I))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    simp only [ENNReal.toReal_ofReal (hχ x), Complex.real_smul,
      negativeR1Phase, real_inner_comm x v])

private theorem negativeR1CompactTest_discrepancy
    (d : ℕ) (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (η : CountingConfiguration d) (v : Rd d) :
    negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η =
      charFun (cutoffMeasure d η.val χ : Measure (Rd d)) v -
        charFun (cutoffMeasure d volume χ : Measure (Rd d)) v -
        (negativeR1MassDiscrepancy d χ η : ℂ) * compactAngularAmplitude d h v := by
  have hμ (μ : Measure (Rd d)) [IsFiniteMeasureOnCompacts μ] :
      (∫ x, negativeR1CompactTest d χ h v x ∂μ) =
        charFun (cutoffMeasure d μ χ : Measure (Rd d)) v -
          ((∫ x, χ x ∂μ : ℝ) : ℂ) * compactAngularAmplitude d h v := by
    have hphase : Integrable (fun x : Rd d => (χ x : ℂ)*negativeR1Phase d v x) μ :=
      (show Continuous _ from by fun_prop).integrable_of_hasCompactSupport
        (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) rfl).mul_right
    calc
      _ = ∫ x, ((χ x : ℂ)*negativeR1Phase d v x -
          (χ x : ℂ)*compactAngularAmplitude d h v) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          change (χ x : ℂ)*(_-_) = _
          ring)
      _ = _ := by
        have hc : Integrable (fun x : Rd d =>
            (χ x : ℂ)*compactAngularAmplitude d h v) μ := χ.integrable.ofReal.mul_const _
        rw [integral_sub hphase hc,
          ← negativeR1_cutoff_charFun d μ χ hχ v,
          integral_mul_const, integral_complex_ofReal]
  rw [negativeCompactTestDiscrepancy, hμ η.val, hμ volume]
  simp only [negativeR1MassDiscrepancy, Complex.ofReal_sub]
  ring

private theorem negativeR1NeutralSigned_amplitude
    (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (η : CountingConfiguration d) (v : Rd d) :
    signedAngularAmplitude d (negativeR1NeutralSigned d χ h η) v =
      negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η := by
  rw [negativeR1CompactTest_discrepancy d χ h hχ η v]
  dsimp only [negativeR1NeutralSigned]
  rw [signedAngularAmplitude_three_finite,
    negativeR1_cutoff_charFun d volume h hh v]
  rfl

private theorem negativeR1CompactTest_amplitude
    (d : ℕ) (χ h : C_c(Rd d, ℝ)) (v k : Rd d) :
    negativeCompactAngularAmplitude d (negativeR1CompactTest d χ h v) k =
      compactAngularAmplitude d χ (k+v) -
        compactAngularAmplitude d h v * compactAngularAmplitude d χ k := by
  have hphase (w : Rd d) :
      Integrable (fun x : Rd d => (χ x : ℂ)*negativeR1Phase d w x) volume :=
    (show Continuous _ from by fun_prop).integrable_of_hasCompactSupport
      (χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) rfl).mul_right
  have hp (x : Rd d) : negativeR1Phase d v x * negativeR1Phase d k x =
      negativeR1Phase d (k+v) x := by
    dsimp only [negativeR1Phase]
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_add_left, Complex.ofReal_add]
    ring
  calc
    _ = ∫ x : Rd d,
        ((χ x : ℂ)*negativeR1Phase d (k+v) x -
          compactAngularAmplitude d h v*((χ x : ℂ)*negativeR1Phase d k x)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by
        change ((χ x : ℂ)*(negativeR1Phase d v x -
          compactAngularAmplitude d h v))*negativeR1Phase d k x = _
        calc
          _ = (χ x : ℂ)*(negativeR1Phase d v x*negativeR1Phase d k x) -
              compactAngularAmplitude d h v*((χ x : ℂ)*negativeR1Phase d k x) := by ring
          _ = _ := by rw [hp x])
    _ = _ := by
      rw [integral_sub (hphase (k+v)) ((hphase k).const_mul _), integral_const_mul]
      rfl

private theorem negativeR1_measurable_complex_countingIntegral
    (d : ℕ) (f : C_c(Rd d, ℂ)) :
    Measurable (fun η : CountingConfiguration d => ∫ x, f x ∂η.val) := by
  let fr : C_c(Rd d, ℝ) := ⟨⟨fun x => (f x).re, by fun_prop⟩,
    f.hasCompactSupport.comp_left (g := Complex.re) rfl⟩
  let fi : C_c(Rd d, ℝ) := ⟨⟨fun x => (f x).im, by fun_prop⟩,
    f.hasCompactSupport.comp_left (g := Complex.im) rfl⟩
  have hr := (Complex.continuous_ofReal.measurable.comp
    (measurable_countingIntegral d fr))
  have hi := (Complex.continuous_ofReal.measurable.comp
    (measurable_countingIntegral d fi)).mul_const Complex.I
  have heq : (fun η : CountingConfiguration d => ∫ x, f x ∂η.val) =
      (fun η : CountingConfiguration d => ((∫ x, fr x ∂η.val : ℝ) : ℂ) +
        ((∫ x, fi x ∂η.val : ℝ) : ℂ)*Complex.I) := by
    funext η
    rw [show (∫ x, fr x ∂η.val) = (∫ x, f x ∂η.val).re from
        integral_re f.integrable,
      show (∫ x, fi x ∂η.val) = (∫ x, f x ∂η.val).im from
        integral_im f.integrable]
    exact (Complex.re_add_im _).symm
  rw [heq]
  exact hr.add hi

private theorem negativeR1CompactTest_joint_measurable
    (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) :
    Measurable (fun p : Rd d × CountingConfiguration d =>
      negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h p.1) p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun (v : Rd d) (η : CountingConfiguration d) =>
      negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η)
  · intro η
    have heq (v : Rd d) := negativeR1CompactTest_discrepancy d χ h hχ η v
    have hc : Continuous (fun v : Rd d =>
        charFun (cutoffMeasure d η.val χ : Measure (Rd d)) v -
          charFun (cutoffMeasure d volume χ : Measure (Rd d)) v -
          (negativeR1MassDiscrepancy d χ η : ℂ) *
            charFun (cutoffMeasure d volume h : Measure (Rd d)) v) :=
      (continuous_charFun.sub continuous_charFun).sub
        (continuous_const.mul continuous_charFun)
    convert hc using 1
    funext v
    rw [heq v, negativeR1_cutoff_charFun d volume h hh v]
    rfl
  · intro v
    exact (negativeR1_measurable_complex_countingIntegral d
      (negativeR1CompactTest d χ h v)).sub measurable_const

private def negativeR1ScaledCorrection
    (d : ℕ) (h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) : C_c(Rd d, ℝ) :=
  (L^d)⁻¹ • angularScaledCompactWindow d h L hL

private theorem negativeR1ScaledCorrection_nonneg
    (d : ℕ) (h : C_c(Rd d, ℝ)) (hh : ∀ x, 0 ≤ h x)
    (L : ℝ) (hL : 0 < L) :
    ∀ x, 0 ≤ negativeR1ScaledCorrection d h L hL x := by
  intro x
  change 0 ≤ (L^d)⁻¹ * h (L⁻¹ • x)
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hL.le d)) (hh _)

private theorem negativeR1ScaledCorrection_amplitude
    (d : ℕ) (h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) (v : Rd d) :
    compactAngularAmplitude d (negativeR1ScaledCorrection d h L hL) v =
      compactAngularAmplitude d h (L • v) := by
  have hscale := compactAngularAmplitude_comp_inv_smul d h L hL v
  calc
    _ = (((L^d)⁻¹ : ℝ) : ℂ) *
        compactAngularAmplitude d (fun x => h (L⁻¹ • x)) v := by
      change (∫ x : Rd d, (((L^d)⁻¹*h (L⁻¹ • x) : ℝ) : ℂ) *
        negativeR1Phase d v x) = _
      simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul]
      rfl
    _ = _ := by
      rw [hscale, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (pow_ne_zero d hL.ne'), Complex.ofReal_one, one_mul]

private theorem negativeR1_scaled_test_amplitude
    (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) (v k : Rd d) :
    negativeCompactAngularAmplitude d
      (negativeR1CompactTest d (angularScaledCompactWindow d χ L hL)
        (negativeR1ScaledCorrection d h L hL) v) k =
      ((L^d : ℝ) : ℂ) * neutralizedAngularAmplitude d χ h (-(L • k)) (L • v) := by
  have hχscale (z : Rd d) :
      compactAngularAmplitude d (angularScaledCompactWindow d χ L hL) z =
        ((L^d : ℝ) : ℂ)*compactAngularAmplitude d χ (L • z) :=
    compactAngularAmplitude_comp_inv_smul d χ L hL z
  rw [negativeR1CompactTest_amplitude, hχscale, hχscale,
    negativeR1ScaledCorrection_amplitude]
  simp only [neutralizedAngularAmplitude, neg_neg, sub_neg_eq_add, smul_add]
  rw [add_comm (L • k) (L • v)]
  ring


/-- The logarithmic heat head of any finite signed measure, including the extended-value case. -/
theorem log_signed_gaussian_head (d : ℕ) (ξ : SignedMeasure (Rd d)) :
    (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (u⁻¹ * Riesz.Analysis.signedKernelQuadratic
      (fun x y : Rd d => Real.exp (-u * ‖x-y‖^2)) ξ)) =
      ∫⁻ v : Rd d, angularMellinKernel d 0 v * ENNReal.ofReal
        (Complex.normSq (signedAngularAmplitude d ξ v)) := by
  let A (v : Rd d) := ENNReal.ofReal (Complex.normSq (signedAngularAmplitude d ξ v))
  have hA : Measurable A := (Complex.continuous_normSq.measurable.comp
    (measurable_signedAngularAmplitude d ξ)).ennreal_ofReal
  have eq (u : ℝ) (hu : 0 < u) :
      ENNReal.ofReal (u⁻¹ * Riesz.Analysis.signedKernelQuadratic
        (fun x y : Rd d => Real.exp (-u * ‖x-y‖^2)) ξ) =
      ∫⁻ v : Rd d, angularHeadBaseNN d 0 (u,v) * A v := by
    obtain ⟨hi,hv⟩ := signedGaussian_angular_fourier d ξ u hu
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hu.le), hv, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun v => mul_nonneg (originalHeatGaussian_nonneg d u hu v) (Complex.normSq_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro v
    simp only [angularHeadBaseNN, A, zero_div, zero_sub, Real.rpow_neg_one,
      ENNReal.ofReal_mul (originalHeatGaussian_nonneg d u hu v), mul_assoc]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => eq u hu.1),
    lintegral_lintegral_swap (μ := volume.restrict (Ioc (0:ℝ) 1)) (ν := (volume : Measure (Rd d)))
      (f := fun u v => angularHeadBaseNN d 0 (u,v) * A v)
      (((measurable_angularHeadBaseNN d 0).mul (hA.comp measurable_snd)).aemeasurable)]
  exact lintegral_congr fun v => lintegral_mul_const' (A v) _ ENNReal.ofReal_ne_top

private theorem compactTest_weighted_tonelli
    (d : ℕ) (s : ℝ) (hs : -2 < s)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d s P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (g : Rd d → ℝ) (hg : Measurable g) :
    (∫⁻ η : CountingConfiguration d, ∫⁻ v : Rd d,
      ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
        (negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η))
        ∂volume ∂countingLawOfSimple d P) =
      ∫⁻ k, ∫⁻ v : Rd d,
        ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
          (compactAngularAmplitude d χ (k+v) -
            compactAngularAmplitude d h v * compactAngularAmplitude d χ k))
          ∂volume ∂originalAngularSpectrumGeneral d s hs P hP hW := by
  let Qc := countingLawOfSimple d P
  let ρ := originalAngularSpectrumGeneral d s hs P hP hW
  letI : IsProbabilityMeasure P := hP.1
  letI : IsProbabilityMeasure Qc := inferInstance
  have hm : Measurable (fun z : Rd d × CountingConfiguration d =>
      ENNReal.ofReal (g z.1) * ENNReal.ofReal (Complex.normSq
        (negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h z.1) z.2))) :=
    (hg.comp measurable_fst).ennreal_ofReal.mul
      (Complex.continuous_normSq.measurable.comp
        (negativeR1CompactTest_joint_measurable d χ h hχ hh)).ennreal_ofReal
  have hn : Measurable (fun z : Rd d × Rd d =>
      ENNReal.ofReal (g z.1) * ENNReal.ofReal (Complex.normSq
        (compactAngularAmplitude d χ (z.2+z.1) -
          compactAngularAmplitude d h z.1 * compactAngularAmplitude d χ z.2))) :=
    (hg.comp measurable_fst).ennreal_ofReal.mul
      (Complex.continuous_normSq.measurable.comp
        (((measurable_compactAngularAmplitude d χ).comp
          (measurable_snd.add measurable_fst)).sub
          (((measurable_compactAngularAmplitude d h).comp measurable_fst).mul
            ((measurable_compactAngularAmplitude d χ).comp measurable_snd)))).ennreal_ofReal
  calc
    _ = ∫⁻ v : Rd d, ∫⁻ η : CountingConfiguration d,
        ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
          (negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η))
          ∂Qc ∂volume :=
      lintegral_lintegral_swap (μ := Qc) (ν := (volume : Measure (Rd d)))
        (f := fun η v => ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
          (negativeCompactTestDiscrepancy d (negativeR1CompactTest d χ h v) η)))
        (hm.comp measurable_swap).aemeasurable
    _ = ∫⁻ v : Rd d, ∫⁻ k,
        ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
          (compactAngularAmplitude d χ (k+v) -
            compactAngularAmplitude d h v * compactAngularAmplitude d χ k)) ∂ρ ∂volume := by
      apply lintegral_congr
      intro v
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        originalAngularSpectrumGeneral_compact_test_nn_variance
          d s hs P hP hW (negativeR1CompactTest d χ h v),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr (fun k => by rw [negativeR1CompactTest_amplitude])
    _ = _ := lintegral_lintegral_swap
      (μ := (volume : Measure (Rd d))) (ν := ρ)
      (f := fun v k => ENNReal.ofReal (g v) * ENNReal.ofReal (Complex.normSq
        (compactAngularAmplitude d χ (k+v) -
          compactAngularAmplitude d h v * compactAngularAmplitude d χ k))) hn.aemeasurable

private theorem negativeR1_lintegral_comp_inv_smul
    (d : ℕ) (f : Rd d → ℝ≥0∞) (hf : Measurable f)
    (L : ℝ) (hL : 0 < L) :
    (∫⁻ v : Rd d, f (L⁻¹ • v) ∂volume) =
      ENNReal.ofReal (L^d) * ∫⁻ v : Rd d, f v ∂volume := by
  calc
    _ = ∫⁻ v : Rd d, f v
        ∂(volume : Measure (Rd d)).map (fun v => L⁻¹ • v) :=
      (lintegral_map hf (measurable_const_smul (L⁻¹))).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul (volume : Measure (Rd d)) (inv_ne_zero hL.ne'),
        lintegral_smul_measure]
      simp only [Rd, finrank_euclideanSpace_fin, inv_pow, inv_inv,
        abs_of_nonneg (pow_nonneg hL.le d), smul_eq_mul]

private theorem scaled_head_lintegral (d : ℕ) (hd : 1 ≤ d)
    (χ h : C_c(Rd d, ℝ)) (hh : (∫ x, h x) = 1) (L : ℝ) (hL : 0 < L) (k : Rd d) :
    (∫⁻ v : Rd d, ENNReal.ofReal (angularMellinReal d 0 v) * ENNReal.ofReal (Complex.normSq
      (negativeCompactAngularAmplitude d (negativeR1CompactTest d (angularScaledCompactWindow d χ L hL)
        (negativeR1ScaledCorrection d h L hL) v) k))) =
      ENNReal.ofReal (L^d) * ENNReal.ofReal (logNeutralHeadProfile d χ h L (-k)) := by
  let a := (L^d : ℝ)
  let f (v : Rd d) : ℝ := angularMellinReal d 0 (L⁻¹ • v) *
    Complex.normSq (neutralizedAngularAmplitude d χ h (L • (-k)) v)
  have hnon (v : Rd d) : 0 ≤ f v := mul_nonneg ENNReal.toReal_nonneg (Complex.normSq_nonneg _)
  have hi : Integrable f volume := logNeutralHeadProfile_integrable d hd χ h hh L hL (-k)
  have hf : Measurable f := (((measurable_angularMellinKernel d 0).ennreal_toReal.comp
    (measurable_const_smul L⁻¹)).mul (Complex.continuous_normSq.measurable.comp
      (((measurable_compactAngularAmplitude d χ).comp (measurable_id.sub measurable_const)).sub
        (measurable_const.mul (measurable_compactAngularAmplitude d h)))))
  have hsq : 0 ≤ a*a := mul_self_nonneg _
  have hpt (v : Rd d) : ENNReal.ofReal (angularMellinReal d 0 v) * ENNReal.ofReal (Complex.normSq
      (negativeCompactAngularAmplitude d (negativeR1CompactTest d (angularScaledCompactWindow d χ L hL)
        (negativeR1ScaledCorrection d h L hL) v) k)) =
      ENNReal.ofReal (a*a) * ENNReal.ofReal (f (L • v)) := by
    rw [negativeR1_scaled_test_amplitude, Complex.normSq_mul, Complex.normSq_ofReal,
      ← ENNReal.ofReal_mul (show 0 ≤ angularMellinReal d 0 v from ENNReal.toReal_nonneg), ← ENNReal.ofReal_mul hsq]
    apply congrArg ENNReal.ofReal
    simp only [f, a, inv_smul_smul₀ hL.ne', smul_neg]
    ring
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hscale := negativeR1_lintegral_comp_inv_smul d (fun v => ENNReal.ofReal (f v))
    hf.ennreal_ofReal L⁻¹ (inv_pos.mpr hL)
  simp only [inv_inv, inv_pow] at hscale
  rw [hscale, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnon), ← mul_assoc,
    ← ENNReal.ofReal_mul hsq]
  congr 2
  dsimp only [a]
  field_simp [pow_ne_zero d hL.ne']


/-- Low-frequency energy of the actual centered, neutralized window, without the scale factor. -/
def logLowNN (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal (u⁻¹ * Riesz.Analysis.signedKernelQuadratic
    (fun x y : Rd d => Real.exp (-u * ‖x-y‖^2)) (negativeR1ScaledInput d χ h L hL η))

private theorem logLowNN_eq_test (d : ℕ) (hd : 0 < d) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) :
    logLowNN d χ h L hL η = ∫⁻ v : Rd d, ENNReal.ofReal (angularMellinReal d 0 v) *
      ENNReal.ofReal (Complex.normSq (negativeCompactTestDiscrepancy d
        (negativeR1CompactTest d (angularScaledCompactWindow d χ L hL)
          (negativeR1ScaledCorrection d h L hL) v) η)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [logLowNN, log_signed_gaussian_head]
  apply lintegral_congr_ae
  have hz : ∀ᵐ v : Rd d ∂volume, v ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hz] with v hv
  rw [angularMellinReal, ENNReal.ofReal_toReal (angularMellinKernel_ne_top d (Nat.cast_pos.mpr hd) hv)]
  congr 2
  exact congrArg Complex.normSq (negativeR1NeutralSigned_amplitude d _ _
    (angularScaledCompactWindow_nonneg d χ hχ L hL) (negativeR1ScaledCorrection_nonneg d h hh L hL) η v)

theorem measurable_logLowNN (d : ℕ) (hd : 0 < d) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (L : ℝ) (hL : 0 < L) :
    Measurable (logLowNN d χ h L hL) := by
  simp_rw [funext (logLowNN_eq_test d hd χ h hχ hh L hL)]
  apply Measurable.lintegral_prod_left
  exact (((measurable_angularMellinKernel d 0).ennreal_toReal.comp measurable_fst).ennreal_ofReal.mul
    (Complex.continuous_normSq.measurable.comp (negativeR1CompactTest_joint_measurable d _ _
      (angularScaledCompactWindow_nonneg d χ hχ L hL) (negativeR1ScaledCorrection_nonneg d h hh L hL))).ennreal_ofReal)

theorem logLowNN_expectation (d : ℕ) (hd : 1 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (hm : (∫ x, h x) = 1)
    (L : ℝ) (hL : 0 < L) :
    (∫⁻ η, logLowNN d χ h L hL η ∂countingLawOfSimple d P) =
      ENNReal.ofReal (L^d) * ∫⁻ k, ENNReal.ofReal (logNeutralHeadProfile d χ h L (-k))
        ∂logSpectrum d P hP hW := by
  simp_rw [logLowNN_eq_test d (by omega) χ h hχ hh L hL]
  rw [compactTest_weighted_tonelli d 0 (by norm_num) P hP hW _ _
    (angularScaledCompactWindow_nonneg d χ hχ L hL) (negativeR1ScaledCorrection_nonneg d h hh L hL)
    (angularMellinReal d 0) (measurable_angularMellinKernel d 0).ennreal_toReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun k => by
    simpa only [negativeR1CompactTest_amplitude] using scaled_head_lintegral d hd χ h hm L hL k

end SphericalRiesz.Localization
