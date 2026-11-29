import Riesz.Logarithmic.FourierTest
import Riesz.Logarithmic.FourierEnvelope
import Riesz.Stationary.NeutralizedFourierBounds
import Riesz.Stationary.AngularMellinEstimates

/-! Sharp neutralized Fourier localization for the low-frequency logarithmic energy. -/

noncomputable section
open MeasureTheory Filter Set RieszShowcase Riesz.Stationary
open scoped Topology Classical CompactlySupported ContDiff

namespace SphericalRiesz.Localization

/-- Pointwise convergence and matching total masses upgrade positive densities
to convergence in integral absolute difference (Scheffé's lemma). -/
private theorem tendsto_abs_sub_of_equal_mass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : ℕ → α → ℝ) (g : α → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hf0 : ∀ n x, 0 ≤ f n x) (hg0 : ∀ x, 0 ≤ g x)
    (hpt : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hmass : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  let m (n : ℕ) (x : α) := min (f n x) (g x)
  have hb (n : ℕ) (x : α) : ‖m n x‖ ≤ g x :=
    (Real.norm_of_nonneg (le_min (hf0 n x) (hg0 x))).le.trans (min_le_right _ _)
  have hmi (n : ℕ) : Integrable (m n) μ :=
    hg.mono' (((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable) (Eventually.of_forall (hb n))
  have hm : Tendsto (fun n => ∫ x, m n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence g
      (fun n => (hmi n).aestronglyMeasurable) hg
      (fun n => Eventually.of_forall (hb n))
      (Eventually.of_forall (fun x => by
        have hc : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)) := tendsto_const_nhds
        simpa only [m, min_self] using (hpt x).min hc))
  have heq (n : ℕ) : (∫ x, |f n x - g x| ∂μ) =
      (∫ x, f n x ∂μ) + (∫ x, g x ∂μ) - (2:ℝ)*(∫ x, m n x ∂μ) := by
    have hs : Integrable (fun x => f n x + g x) μ := (hf n).add hg
    rw [← integral_const_mul, ← integral_add (hf n) hg,
      ← integral_sub hs ((hmi n).const_mul 2)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      change |f n x - g x| = (f n x + g x) - 2*min (f n x) (g x)
      rcases le_total (f n x) (g x) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring)
  have ht := (hmass.add_const (∫ x, g x ∂μ)).sub (hm.const_mul 2)
  simpa only [heq, show (∫ x, g x ∂μ) + (∫ x, g x ∂μ) - 2*(∫ x, g x ∂μ) = 0 by ring] using ht


private theorem amplitude_vanishes_at_infinity (d : ℕ) (χ : C_c(Rd d, ℝ))
    (hχ : ContDiff ℝ ∞ χ) (t : ℕ → Rd d) (ht : Tendsto (fun n => ‖t n‖) atTop atTop) :
    Tendsto (fun n => compactAngularAmplitude d χ (t n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hdec⟩ := compactSmoothWindow_angular_density_decay d χ hχ
  have hlarge : Tendsto (fun n => 1+‖t n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left zero_le_one) ht
  have hpow := (tendsto_rpow_neg_atTop
    (show (0 : ℝ) < ((2*d+2 : ℕ):ℝ) by positivity)).comp hlarge
  have hsq := squeeze_zero (fun n => Complex.normSq_nonneg (compactAngularAmplitude d χ (t n)))
    (fun n => hdec (t n)) (by simpa only [mul_zero, Function.comp_def] using hpow.const_mul C)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_zero_right, Complex.norm_def, Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private def translatedDensity (d : ℕ) (χ h : C_c(Rd d, ℝ)) (t z : Rd d) : ℝ :=
  ‖t‖ ^ ((d:ℝ)+1) * neutralizedFourierProfile d 1 χ h t (z+t)

/-- The translated negative-exponent densities converge pointwise away from bounded frequencies. -/
private theorem translatedDensity_tendsto (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (hχ : ContDiff ℝ ∞ χ) (t : ℕ → Rd d) (ht : Tendsto (fun n => ‖t n‖) atTop atTop)
    (z : Rd d) : Tendsto (fun n => translatedDensity d χ h (t n) z) atTop
      (𝓝 (compactAngularDensity d χ z)) := by
  let p : ℝ := (d:ℝ)+1
  let T : ℕ → ℝ := fun n => ‖t n‖
  let R : ℕ → ℝ := fun n => ‖z+t n‖
  have hT : Tendsto T atTop atTop := ht
  have hreverse (n : ℕ) : |R n-T n| ≤ ‖z‖ := by
    simpa only [R,T,add_sub_cancel_right] using abs_norm_sub_norm_le (z+t n) (t n)
  have hpos : ∀ᶠ n in atTop, 0 < T n := hT.eventually (eventually_gt_atTop 0)
  have habs : Tendsto (fun n => |R n/T n-1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg _)) _ (hT.const_div_atTop ‖z‖)
    filter_upwards [hpos] with n hn
    rw [show R n/T n-1 = (R n-T n)/T n by rw [sub_div, div_self hn.ne'], abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hreverse n) hn.le
  have hratio : Tendsto (fun n => R n/T n) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [Real.dist_eq] using habs)
  have hinverse : Tendsto (fun n => T n / R n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio.inv₀ one_ne_zero
  have hpower : Tendsto (fun n => (T n/R n)^p) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hinverse.rpow_const (.inl one_ne_zero)
  have hat := amplitude_vanishes_at_infinity d χ hχ (fun n => -t n) (by simpa using ht)
  have hcorNorm : Tendsto (fun n => ‖compactAngularAmplitude d χ (-t n)*
      compactAngularAmplitude d h (z+t n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (by simpa only [norm_zero, zero_mul] using hat.norm.mul_const (angularAbsoluteMass d h))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (compactAngularAmplitude_norm_le_absoluteMass d h (z+t n)) (norm_nonneg _)
  have hcor : Tendsto (fun n => compactAngularAmplitude d χ (-t n)*
      compactAngularAmplitude d h (z+t n)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_zero_right] using hcorNorm)
  have hz : Tendsto (fun n => compactAngularAmplitude d χ z -
      compactAngularAmplitude d χ (-t n)*compactAngularAmplitude d h (z+t n))
      atTop (𝓝 (compactAngularAmplitude d χ z)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hcor
  have hs := hpower.mul ((Complex.continuous_normSq.tendsto _).comp hz)
  apply Filter.Tendsto.congr' (h := by simpa only [Function.comp_def, one_mul, compactAngularDensity] using hs)
  refine Eventually.of_forall (fun n => ?_)
  change (‖t n‖ / ‖z+t n‖)^p * _ = _
  rw [Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  simp only [translatedDensity,
    neutralizedFourierProfile, neutralizedAngularAmplitude, add_sub_cancel_right,
    Real.rpow_neg (norm_nonneg _), div_eq_mul_inv, p, mul_assoc]


private theorem density_integrable (d : ℕ) (χ : C_c(Rd d, ℝ)) (hχ : ContDiff ℝ ∞ χ) :
    Integrable (compactAngularDensity d χ) := by
  obtain ⟨C,hC,hdec⟩ := compactSmoothWindow_angular_density_decay d χ hχ
  have hI := integrable_one_add_norm (E := Rd d) (μ := volume)
    (r := ((2*d+2 : ℕ) : ℝ)) (by simp only [Rd, finrank_euclideanSpace_fin]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
  apply (hI.const_mul C).mono' (measurable_compactAngularDensity d χ).aestronglyMeasurable
  exact Eventually.of_forall (fun k => (Real.norm_of_nonneg
    (compactAngularDensity_nonneg d χ k)).le.trans (hdec k))

private theorem translatedDensity_integrable (d : ℕ) (hd : 1 ≤ d) (χ h : C_c(Rd d, ℝ))
    (hh : (∫ x : Rd d, h x) = 1) (t : Rd d) : Integrable (translatedDensity d χ h t) := by
  have hi := (neutralizedFourierProfile_integrable d hd 1 (by norm_num) (by norm_num) χ h hh t).1
  exact ((measurePreserving_add_right volume t).integrable_comp_of_integrable hi).const_mul _

private theorem translatedDensity_l1_tendsto (d : ℕ) (hd : 1 ≤ d) (χ h : C_c(Rd d, ℝ))
    (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ h) (hh : (∫ x : Rd d, h x)=1)
    (t : ℕ → Rd d) (ht : Tendsto (fun n => ‖t n‖) atTop atTop) :
    Tendsto (fun n => ∫ z, |translatedDensity d χ h (t n) z - compactAngularDensity d χ z|)
      atTop (𝓝 0) := by
  apply tendsto_abs_sub_of_equal_mass _ _
    (fun n => translatedDensity_integrable d hd χ h hh (t n)) (density_integrable d χ hχ)
    (fun n z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Complex.normSq_nonneg _)))
    (compactAngularDensity_nonneg d χ) (translatedDensity_tendsto d χ h hχ t ht)
  obtain ⟨_,_,_,hsharp⟩ := neutralizedFourierF_scaled_bound_and_sharp_limit d hd 1
    (by norm_num) (by norm_num) χ h hχ hH hh
  simpa only [translatedDensity, integral_const_mul, integral_add_right_eq_self,
    compactAngularDensity, compactSmoothWindow_angular_plancherel d χ hχ,
    neutralizedFourierF] using hsharp t ht


/-- The Mellin head seen through a mass-neutralized smooth window converges
to its true logarithmic multiplier at every nonzero frequency. -/
theorem logNeutralHeadProfile_tendsto (d : ℕ) (hd : 1 ≤ d)
    (χ h : C_c(Rd d, ℝ)) (hχ : ContDiff ℝ ∞ χ) (hH : ContDiff ℝ ∞ h)
    (hh : (∫ x : Rd d, h x)=1) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hLinf : Tendsto L atTop atTop) (k : Rd d) (hk : k ≠ 0) :
    Tendsto (fun n => logNeutralHeadProfile d χ h (L n) k) atTop
      (𝓝 (angularMellinReal d 0 k * ((2 * Real.pi)^d * ∫ x : Rd d, (χ x)^2))) := by
  let t (n : ℕ) := L n • k
  let x (n : ℕ) (z : Rd d) := (L n)⁻¹ • (z+t n)
  let w (n : ℕ) (z : Rd d) := angularMellinReal d 0 (x n z) * ‖x n z‖^(d+1) / ‖k‖^(d+1)
  have hk0 : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hkpow : 0 < ‖k‖^(d+1) := pow_pos hk0 _
  have ht : Tendsto (fun n => ‖t n‖) atTop atTop := by
    simpa only [t, norm_smul, Real.norm_eq_abs, abs_of_pos (hL _)] using
      (Filter.Tendsto.atTop_mul_const hk0 hLinf)
  have hx (z : Rd d) : Tendsto (fun n => x n z) atTop (𝓝 k) := by
    have ha := (tendsto_inv_atTop_zero.comp hLinf).smul_const z
    have he (n : ℕ) : x n z = (L n)⁻¹ • z + k := by
      simp [x, t, smul_add, smul_smul, (hL n).ne']
    simpa only [he, Function.comp_def, zero_smul, zero_add] using ha.add_const k
  have hw (z : Rd d) : Tendsto (fun n => w n z) atTop (𝓝 (angularMellinReal d 0 k)) := by
    have hM := (continuousAt_angularMellinReal d
      (show (0:ℝ) < d from Nat.cast_pos.mpr (by omega)) hk).tendsto.comp (hx z)
    simpa only [w, Function.comp_def, mul_div_cancel_right₀ _ hkpow.ne'] using
      (hM.mul ((hx z).norm.pow (d+1))).div_const (‖k‖^(d+1))
  have hwm (n : ℕ) : AEStronglyMeasurable (w n) volume := by
    have hxm : Measurable (x n) := measurable_const_smul _ |>.comp (measurable_id.add_const _)
    exact ((((measurable_angularMellinKernel d 0).ennreal_toReal.comp hxm).mul
      (hxm.norm.pow_const (d+1))).div_const _).aestronglyMeasurable
  obtain ⟨A,hA,hM⟩ := log_mellin_bounds d hd
  have hwB (n : ℕ) : ∀ᵐ z ∂(volume : Measure (Rd d)), |w n z| ≤ A/‖k‖^(d+1) :=
    Eventually.of_forall (fun z => by
      have hpos : 0 ≤ w n z := div_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (norm_nonneg _) _)) hkpow.le
      rw [abs_of_nonneg hpos]
      exact div_le_div_of_nonneg_right (hM (x n z)).2 hkpow.le)
  have hlim := SphericalRiesz.LogFourierTest.tendsto_integral_mul_of_l1 volume
    (fun n => translatedDensity d χ h (t n)) w (compactAngularDensity d χ)
    (fun _ => angularMellinReal d 0 k) (A/‖k‖^(d+1))
    (fun n => translatedDensity_integrable d hd χ h hh (t n)) (density_integrable d χ hχ)
    (translatedDensity_l1_tendsto d hd χ h hχ hH hh t ht) hwm hwB (Eventually.of_forall hw)
  have heq (n : ℕ) (z : Rd d) : w n z * translatedDensity d χ h (t n) z =
      angularMellinReal d 0 (x n z) * Complex.normSq (neutralizedAngularAmplitude d χ h (t n) (z+t n)) := by
    by_cases hz : z+t n = 0
    · simp only [translatedDensity, neutralizedFourierProfile, hz, neutralizedAngularAmplitude_zero d χ h hh,
        Complex.normSq_zero, mul_zero]
    have hz0 : 0 < ‖z+t n‖ := norm_pos_iff.mpr hz
    have hp : ((d:ℝ)+1) = ((d+1:ℕ):ℝ) := by push_cast; rfl
    simp only [w, x, t, translatedDensity, neutralizedFourierProfile, hp, Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hL n)),
      abs_of_pos (hL n), mul_pow, inv_pow]
    field_simp [(hL n).ne', hk0.ne', show ‖z + L n • k‖ ≠ 0 from hz0.ne']
  have hIeq (n : ℕ) : (∫ z, w n z * translatedDensity d χ h (t n) z) =
      logNeutralHeadProfile d χ h (L n) k := by
    simp_rw [heq n]
    exact integral_add_right_eq_self
      (fun v => angularMellinReal d 0 ((L n)⁻¹ • v) *
        Complex.normSq (neutralizedAngularAmplitude d χ h (t n) v)) (t n)
  simpa only [hIeq, integral_const_mul, compactAngularDensity,
    compactSmoothWindow_angular_plancherel d χ hχ] using hlim


end SphericalRiesz.Localization
