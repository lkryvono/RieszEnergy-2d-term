import Riesz.Logarithmic.Discrepancy
import Riesz.Stationary.PositiveWindowConvergence
import Riesz.Stationary.NegativeCompactTestVariance
import Riesz.Stationary.NegativeHeatSpectrum
import Riesz.Stationary.AngularSpectrumPolynomialTail

/-! Low-frequency spectral localization of a finite logarithmic energy law. -/

noncomputable section

open MeasureTheory Filter RieszShowcase Riesz.Stationary Set
open Riesz.Configuration
open scoped ENNReal Classical Topology CompactlySupported

namespace SphericalRiesz.Localization

/-- The angular spectrum constructed from a law of finite centered logarithmic energy. -/
abbrev logSpectrum (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :=
  originalAngularSpectrumGeneral d 0 (by norm_num) P hP hW

/-- The small-scale heat trace equals the positive remainder exactly. -/
theorem log_spectrum_heat_head (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂logSpectrum d P hP hW) =
      ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) * gaussianRemainder d P u := by
  rw [lintegral_generalAngularSpectrum_originalHeatGaussian d 0 (by norm_num) P hP hW hu.1]
  have hB := one_le_B_of_le_pi d u hu.1 (hu.2.trans (by linarith only [Real.two_le_pi]))
  have hQ := Q_ne_top_of_W_ne_top_of_neg_two_lt d 0 (by norm_num) P hW u hu.1
  rw [show (Q d P u).toReal + 1 - B d u = (Q d P u).toReal - (B d u - 1) by ring,
    ENNReal.ofReal_sub _ (sub_nonneg.mpr hB), ENNReal.ofReal_toReal hQ,
    gaussianRemainder, max_eq_left (sub_nonneg.mpr hB)]


/-- Finite endpoint energy controls the entire low-frequency Mellin integral. -/
theorem log_spectrum_head_finite (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    (∫⁻ k, angularMellinKernel d 0 k ∂logSpectrum d P hP hW) ≠ ∞ := by
  let ρ := logSpectrum d P hP hW
  let C : ℝ≥0∞ := ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹)
  let w (u : ℝ) := ENNReal.ofReal (u ^ ((0 : ℝ) / 2 - 1))
  have hI := weighted_gaussianRemainder_lintegral_ne_top_of_W_ne_top_of_neg_two_lt
    d 0 (by norm_num) P hW
  have hHead : (∫⁻ u in Ioc (0 : ℝ) 1, w u * gaussianRemainder d P u) ≠ ∞ :=
    ne_top_of_le_ne_top hI (lintegral_mono_set (fun _ hu => hu.1))
  have hex : (∫⁻ k, angularMellinKernel d 0 k ∂ρ) =
      ∫⁻ u in Ioc (0 : ℝ) 1, w u * ∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂ρ := by
    unfold angularMellinKernel
    rw [lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioc (0 : ℝ) 1))
      (f := fun k u => w u * ENNReal.ofReal (originalHeatGaussian d u k))
      ((measurable_angularHeadBaseNN d 0).comp measurable_swap).aemeasurable]
    dsimp only [w]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change (∫⁻ k, angularMellinKernel d 0 k ∂ρ) ≠ ∞
  rw [hex]
  have heq : (fun u => w u * ∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂ρ)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u => C * (w u * gaussianRemainder d P u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [show (∫⁻ k, ENNReal.ofReal (originalHeatGaussian d u k) ∂ρ) =
      C * gaussianRemainder d P u from log_spectrum_heat_head d P hP hW hu, mul_left_comm]
  rw [lintegral_congr_ae heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHead

theorem log_spectrum_ae_ne_zero {d : ℕ} (hd : 0 < d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    ∀ᵐ k ∂logSpectrum d P hP hW, k ≠ 0 := by
  have hf := log_spectrum_head_finite d P hP hW
  filter_upwards [ae_lt_top (measurable_angularMellinKernel d 0) hf] with k hk
  rintro rfl
  simp only [angularMellinKernel_zero d (Nat.cast_pos.mpr hd), lt_self_iff_false] at hk

theorem log_spectrum_mellin_integrable (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    Integrable (angularMellinReal d 0) (logSpectrum d P hP hW) :=
  integrable_toReal_of_lintegral_ne_top (measurable_angularMellinKernel d 0).aemeasurable
    (log_spectrum_head_finite d P hP hW)

/-- The checked heat trace bounds the Gaussian mass of the actual spectrum. -/
theorem log_spectrum_gaussian_mass_le
    (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1 / 4) :
    (∫⁻ k, ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2))
      ∂logSpectrum d P hP hW) ≤
        ENNReal.ofReal (((4 * Real.pi) ^ (-((d : ℝ) / 2)) *
          ((Q d P 1).toReal + 1)) * τ ^ (-((d : ℝ) / 2))) := by
  have ht : 0 < τ / 2 := by positivity
  have hu : 1 ≤ 1 / (8 * (τ / 2)) :=
    (le_div_iff₀ (show 0 < 8 * (τ / 2) by positivity)).mpr (by nlinarith)
  have hQ1 : Q d P 1 ≠ ∞ := Q_ne_top_of_W_ne_top_of_neg_two_lt d 0 (by norm_num) P hW 1 (by norm_num)
  have hQle : (Q d P (1 / (8 * (τ / 2)))).toReal ≤ (Q d P 1).toReal :=
    ENNReal.toReal_mono hQ1 (antitone_Q d P hu)
  have hmass :
      (∫⁻ k, ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2))
        ∂logSpectrum d P hP hW) =
      ENNReal.ofReal ((8 * Real.pi * (τ / 2)) ^ (-((d : ℝ) / 2)) *
        ((Q d P (1 / (8 * (τ / 2)))).toReal + 1) - 1) := by
    simpa only [heatSpectralWeight, show (2 : ℝ) * (τ / 2) = τ by ring] using
      lintegral_originalAngularSpectrumGeneral_heatSpectralWeight_eq d 0 (by norm_num) P hP hW (τ / 2) ht
  have hbound : ENNReal.ofReal ((8 * Real.pi * (τ / 2)) ^ (-((d : ℝ) / 2)) *
      ((Q d P (1 / (8 * (τ / 2)))).toReal + 1) - 1) ≤
      ENNReal.ofReal ((8 * Real.pi * (τ / 2)) ^ (-((d : ℝ) / 2)) *
        ((Q d P 1).toReal + 1)) := ENNReal.ofReal_le_ofReal
    ((sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hQle 1)
        (Real.rpow_pos_of_pos (show 0 < 8 * Real.pi * (τ / 2) by positivity) _).le))
  refine (hmass.le.trans hbound).trans_eq ?_
  rw [show 8 * Real.pi * (τ / 2) = (4 * Real.pi) * τ by ring,
    Real.mul_rpow (show 0 ≤ 4 * Real.pi by positivity) hτ.le]
  exact congrArg ENNReal.ofReal (mul_right_comm _ _ _)

/-- The original finite-energy law supplies the spectral domination tail. -/
theorem log_spectrum_tail_integrable
    (d : ℕ) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    Integrable (fun k => (1 + ‖k‖) ^ (-((d + 2 : ℕ) : ℝ)))
      (logSpectrum d P hP hW) := by
  exact integrable_polynomialTail_of_gaussianMass_bound d
    (logSpectrum d P hP hW)
    ((4 * Real.pi) ^ (-((d : ℝ) / 2)) * ((Q d P 1).toReal + 1)) (1 / 4)
    (by positivity) (by norm_num)
    (fun τ hτ hsmall => log_spectrum_gaussian_mass_le d P hP hW τ hτ hsmall)



/-- Finiteness of the centered energy depends only on the raw logarithmic mass. -/
theorem log_W_ne_top_iff (d : ℕ) (P : ConfigurationLaw d) :
    W d 0 P ≠ ⊤ ↔ (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ *
      gaussianRemainder d P u) ≠ ∞ := by
  constructor
  · intro h
    simpa only [zero_div, zero_sub, Real.rpow_neg_one] using
      weighted_gaussianRemainder_lintegral_ne_top_of_W_ne_top_of_neg_two_lt d 0 (by norm_num) P h
  · intro h
    have hz : c0 d 0 = 0 := by simp [c0]
    simp only [W, hz, EReal.coe_zero, zero_add, zero_div, zero_sub, Real.rpow_neg_one]
    exact mt EReal.coe_ennreal_eq_top_iff.mp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)

private def dyadicSpectralEnvelope {d : ℕ} (k : Rd d) : ℝ :=
  (‖k‖ ^ d * (1 + ‖k‖ ^ d))⁻¹

private theorem dyadicSpectralEnvelope_tail {d : ℕ} (hd : 2 ≤ d) {k : Rd d}
    (hk : 1 ≤ ‖k‖) : dyadicSpectralEnvelope k ≤
      (2 : ℝ) ^ (d+2) * (1+‖k‖) ^ (-((d+2 : ℕ) : ℝ)) := by
  have hnorm : 0 < ‖k‖ := zero_lt_one.trans_le hk
  have hpos : 0 < ‖k‖^d := pow_pos hnorm _
  rw [dyadicSpectralEnvelope, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (mul_pos hpos (by positivity)) (pow_pos (by positivity) _)).mpr
  rw [one_mul]
  calc
    (1+‖k‖)^(d+2) ≤ (2*‖k‖)^(d+2) := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2:ℝ)^(d+2) * ‖k‖^(d+2) := mul_pow _ _ _
    _ ≤ (2:ℝ)^(d+2) * (‖k‖^d * (1+‖k‖^d)) := by
      gcongr
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hk hd).trans (by linarith)) hpos.le

theorem log_spectrum_dyadic_envelope_integrable (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    Integrable (fun k : Rd d => (‖k‖^d * (1+‖k‖^d))⁻¹) (logSpectrum d P hP hW) := by
  let c := angularMellinPrefactor d * (4 : ℝ) ^ (angularMellinOrder d 0 + 1) / 8 * Real.exp (-2)
  have hc : 0 < c := by
    dsimp [c]
    positivity [angularMellinPrefactor_pos d]
  have hK := log_spectrum_mellin_integrable d P hP hW
  have hT := log_spectrum_tail_integrable d P hP hW
  have hI := (hK.const_mul c⁻¹).add (hT.const_mul ((2:ℝ)^(d+2)))
  refine hI.mono' (by fun_prop) ?_
  filter_upwards [log_spectrum_ae_ne_zero (by omega : 0 < d) P hP hW] with k hk
  change ‖(‖k‖ ^ d * (1 + ‖k‖ ^ d))⁻¹‖ ≤ c⁻¹ * angularMellinReal d 0 k +
    (2:ℝ)^(d+2) * (1+‖k‖)^(-((d+2:ℕ):ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : 1 ≤ ‖k‖
  · exact (dyadicSpectralEnvelope_tail hd h).trans (le_add_of_nonneg_left
      (mul_nonneg (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg))
  · have hnear := angularMellinReal_ge_riesz_near d
        (show (0:ℝ)<d by exact_mod_cast (by omega : 0 < d)) hk (by linarith : ‖k‖ ≤ 2)
    simp only [sub_zero, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at hnear
    have hdom : (‖k‖^d)⁻¹ ≤ c⁻¹ * angularMellinReal d 0 k :=
      (le_inv_mul_iff₀ hc).mpr hnear
    have hprod : ‖k‖ ^ d ≤ ‖k‖^d * (1+‖k‖^d) := by
      nlinarith [sq_nonneg (‖k‖^d)]
    exact ((inv_anti₀ (pow_pos (norm_pos_iff.mpr hk) d) hprod).trans hdom).trans
      (le_add_of_nonneg_right (by positivity))


/-- The dyadic majorant has a telescoping primitive after radial scaling. -/
private theorem sum_dyadic_rational_bound (A r : ℝ) (hA : 2 ≤ A) (hr : 0 < r)
    (n : ℕ) : (∑ j ∈ Finset.range n, A^j / (1+A^j*r)^2) ≤
      2 / (r * (1+r)) := by
  let g (j : ℕ) := (1+A^j*r)⁻¹
  have hApos : 0 < A := by linarith
  have hterm (j : ℕ) : A^j / (1+A^j*r)^2 ≤ (2/r)*(g j-g (j+1)) := by
    let t := A^j*r
    have ht : 0 < t := mul_pos (pow_pos hApos _) hr
    have hp : 0 < 1+t := by linarith
    have hq : 0 < 1+A*t := by positivity
    have hdiff : g j - g (j+1) = (t*(A-1))/((1+t)*(1+A*t)) := by
      change (1+A^j*r)⁻¹ - (1+A^(j+1)*r)⁻¹ = _
      rw [pow_succ, show A^j * A * r = A*t by dsimp [t]; ring]
      change (1+t)⁻¹ - (1+A*t)⁻¹ = _
      field_simp
      ring
    rw [hdiff]
    change A^j / (1+t)^2 ≤ _
    have hscalar : 1 + A*t ≤ 2*(A-1)*(1+t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) ht.le]
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) (show 0 < r*((1+t)*(1+A*t)) by positivity)).mpr
    calc
      _ = (t*(1+t))*(1+A*t) := by dsimp [t]; ring
      _ ≤ (t*(1+t))*(2*(A-1)*(1+t)) := mul_le_mul_of_nonneg_left hscalar (mul_nonneg ht.le hp.le)
      _ = _ := by ring 
  calc
    _ ≤ ∑ j ∈ Finset.range n, (2/r)*(g j-g (j+1)) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = (2/r)*(g 0-g n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ (2/r)*g 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [g]; positivity)) (by positivity)
    _ = _ := by simp [g, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]


open scoped ContDiff in
private theorem log_window_decay (d : ℕ) (χ : C_c(Rd d, ℝ)) (hsm : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Rd d, compactAngularDensity d χ k ≤ C / (1+‖k‖^d)^2 := by
  obtain ⟨C, hC, hdec⟩ := compactSmoothWindow_angular_density_decay d χ hsm
  refine ⟨4*C, by positivity, fun k => (hdec k).trans ?_⟩
  have hz : 0 ≤ ‖k‖ := norm_nonneg k
  have hbase : 1 ≤ 1+‖k‖ := by linarith
  have h₁ : 1+‖k‖^d ≤ 2*(1+‖k‖)^d := by
    have ha : 1 ≤ (1+‖k‖)^d := one_le_pow₀ hbase
    have hb := pow_le_pow_left₀ hz (by linarith : ‖k‖ ≤ 1+‖k‖) d
    linarith
  have h₂ : (1+‖k‖^d)^2 ≤ 4*(1+‖k‖)^(2*d+2) := by
    calc
      _ ≤ (2*(1+‖k‖)^d)^2 := pow_le_pow_left₀ (by positivity) h₁ _
      _ = 4*((1+‖k‖)^(d*2)) := by rw [pow_mul, mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) (by norm_num)
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ C*(4*(1+‖k‖)^(2*d+2)) := mul_le_mul_of_nonneg_left h₂ hC.le
    _ = _ := by ring

/-- Uniform summability estimate for the rescaled Fourier variance densities. -/
private theorem log_window_partial_sum (d : ℕ) (hd : 2 ≤ d)
    (χ : C_c(Rd d, ℝ)) (C : ℝ) (hC : 0 < C)
    (hdec : ∀ k : Rd d, compactAngularDensity d χ k ≤ C/(1+‖k‖^d)^2)
    (n : ℕ) (k : Rd d) (hk : k ≠ 0) :
    (∑ j ∈ Finset.range n, ((2:ℝ)^j)^d * compactAngularDensity d χ ((2:ℝ)^j • k))
      ≤ (2*C) * (‖k‖^d * (1+‖k‖^d))⁻¹ := by
  let A := (2:ℝ)^d
  have hA : 2 ≤ A := by
    change (2:ℝ) ≤ 2^d
    simpa only [pow_one] using (pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (by omega : 1 ≤ d))
  have hr : 0 < ‖k‖^d := pow_pos (norm_pos_iff.mpr hk) _
  have hj (j : ℕ) : ((2:ℝ)^j)^d = A^j := by simp only [A, ← pow_mul, Nat.mul_comm]
  calc
    _ ≤ ∑ j ∈ Finset.range n, C*(A^j / (1+A^j*‖k‖^d)^2) := by
      apply Finset.sum_le_sum
      intro j _
      have hbound := mul_le_mul_of_nonneg_left (hdec ((2:ℝ)^j • k))
        (by positivity : 0 ≤ ((2:ℝ)^j)^d)
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2:ℝ)^j),
        mul_pow, hj] at hbound
      rw [hj]
      exact hbound.trans_eq (by ring)
    _ = C*(∑ j ∈ Finset.range n, A^j / (1+A^j*‖k‖^d)^2) := (Finset.mul_sum ..).symm
    _ ≤ C * (2/(‖k‖^d*(1+‖k‖^d))) :=
      mul_le_mul_of_nonneg_left (sum_dyadic_rational_bound A _ hA hr n) hC.le
    _ = _ := by ring


open scoped ContDiff in
/-- The spectral integrals of all dyadic variance densities are summable. -/
theorem log_window_variance_integrals_summable (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ : C_c(Rd d, ℝ)) (hsm : ContDiff ℝ ∞ χ) :
    Summable (fun j : ℕ => ∫ k, ((2:ℝ)^j)^d *
      compactAngularDensity d χ ((2:ℝ)^j • k) ∂logSpectrum d P hP hW) := by
  obtain ⟨C,hC,hdec⟩ := log_window_decay d χ hsm
  let v (j : ℕ) (k : Rd d) := ((2:ℝ)^j)^d * compactAngularDensity d χ ((2:ℝ)^j • k)
  let g (k : Rd d) := (2*C) * (‖k‖^d * (1+‖k‖^d))⁻¹
  let ρ := logSpectrum d P hP hW
  have hgi : Integrable g ρ := (log_spectrum_dyadic_envelope_integrable d hd P hP hW).const_mul _
  have hnn (j : ℕ) (k : Rd d) : 0 ≤ v j k :=
    mul_nonneg (by positivity) (compactAngularDensity_nonneg _ _ _)
  have hsum (n : ℕ) : ∀ᵐ k ∂ρ, (∑ j ∈ Finset.range n, v j k) ≤ g k :=
    (log_spectrum_ae_ne_zero (by omega : 0<d) P hP hW).mono
      (fun k hk => log_window_partial_sum d hd χ C hC hdec n k hk)
  have hvi (j : ℕ) : Integrable (v j) ρ := by
    apply hgi.mono' (((measurable_compactAngularDensity d χ).comp
      (measurable_const_smul ((2:ℝ)^j))).const_mul (((2:ℝ)^j)^d)).aestronglyMeasurable
    filter_upwards [hsum (j+1)] with k hk
    change ‖v j k‖ ≤ g k
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j k)]
    exact (Finset.single_le_sum (fun i _ => hnn i k) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans hk
  apply summable_of_sum_range_le (c := ∫ k, g k ∂ρ)
    (fun j => integral_nonneg (hnn j))
  intro n
  change (∑ j ∈ Finset.range n, ∫ k, v j k ∂ρ) ≤ _
  rw [← integral_finsetSum _ (fun j _ => hvi j)]
  exact integral_mono_ae (integrable_finsetSum _ (fun j _ => hvi j)) hgi (hsum n)

private def complexTestOfReal (d : ℕ) (φ : C_c(Rd d, ℝ)) : C_c(Rd d, ℂ) :=
  ⟨⟨fun x => (φ x : ℂ), by fun_prop⟩, φ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) rfl⟩

/-- Variance of the physical number discrepancy for a scaled smooth cutoff. -/
def logWindowVariance (d : ℕ) (P : ConfigurationLaw d) (χ : C_c(Rd d, ℝ)) (L : ℝ) :=
  ∫ η : CountingConfiguration d,
    ((∫ x, χ (L⁻¹ • x) ∂η.val) - (∫ x, χ (L⁻¹ • x) ∂volume))^2 ∂countingLawOfSimple d P

/-- Endpoint spectral variance identity at the volume normalization. -/
theorem logWindowVariance_eq (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (hW : W d 0 P ≠ ⊤) (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    logWindowVariance d P χ L / L^d =
      ∫ k, L^d * compactAngularDensity d χ (L • k) ∂logSpectrum d P hP hW := by
  let φ := angularScaledCompactWindow d χ L hL
  let f := complexTestOfReal d φ
  let ρ := logSpectrum d P hP hW
  have hvar := (originalAngularSpectrumGeneral_compact_test_variance d 0 (by norm_num) P hP hW f).2.2.2.2
  have hdisc (η : CountingConfiguration d) : Complex.normSq (negativeCompactTestDiscrepancy d f η) =
      ((∫ x, χ (L⁻¹ • x) ∂η.val) - ∫ x, χ (L⁻¹ • x) ∂volume)^2 := by
    change Complex.normSq ((∫ x, (φ x : ℂ) ∂η.val) - ∫ x, (φ x : ℂ) ∂volume) = _
    rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub, Complex.normSq_ofReal, pow_two]
    rfl
  have hamp (k : Rd d) : Complex.normSq (negativeCompactAngularAmplitude d f k) =
      (L^d) * (L^d * compactAngularDensity d χ (L • k)) := by
    have he : negativeCompactAngularAmplitude d f k =
        ((L^d : ℝ) : ℂ) * compactAngularAmplitude d χ (L • k) :=
      compactAngularAmplitude_comp_inv_smul d χ L hL k
    rw [he, Complex.normSq_mul, Complex.normSq_ofReal, mul_assoc]; rfl
  simp_rw [hdisc, hamp, integral_const_mul] at hvar
  change logWindowVariance d P χ L =
    (L^d) * ((L^d) * ∫ k, compactAngularDensity d χ (L • k) ∂ρ) at hvar
  rw [hvar, integral_const_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ hL.ne')]

open scoped ContDiff in
/-- Physical variance is summable after dividing by dyadic volume. -/
theorem logWindowVariance_summable (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ : C_c(Rd d, ℝ)) (hsm : ContDiff ℝ ∞ χ) :
    Summable (fun j : ℕ => logWindowVariance d P χ ((2:ℝ)^j) / ((2:ℝ)^j)^d) := by
  simpa only [logWindowVariance_eq d P hP hW χ _ (pow_pos (by norm_num : 0<(2:ℝ)) _)] using
    log_window_variance_integrals_summable d hd P hP hW χ hsm


open scoped ContDiff in
/-- Dyadic localization and the selected logarithmic gain for actual centered counts,
as in the variance conclusions of the manuscript's neutral localization lemma. -/
theorem logWindowVariance_dyadic (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ : C_c(Rd d, ℝ)) (hsm : ContDiff ℝ ∞ χ) :
    Tendsto (fun j : ℕ => logWindowVariance d P χ ((2:ℝ)^j) / ((2:ℝ)^j)^d)
      atTop (𝓝 0) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => logWindowVariance d P χ ((2:ℝ)^φ i) *
        Real.log ((2:ℝ)^φ i) / ((2:ℝ)^φ i)^d) atTop (𝓝 0) := by
  let V (m : ℕ) := logWindowVariance d P χ (m:ℝ)
  have hV (m : ℕ) : 0 ≤ V m := integral_nonneg (fun η => sq_nonneg _)
  have he : dyadicVarianceDensity d V =
      fun j : ℕ => logWindowVariance d P χ ((2:ℝ)^j) / ((2:ℝ)^j)^d := by
    funext j
    simp only [dyadicVarianceDensity, V, Nat.cast_pow, Nat.cast_ofNat]
  have hsum : Summable (dyadicVarianceDensity d V) := he ▸ logWindowVariance_summable d hd P hP hW χ hsm
  simpa only [he, V, Nat.cast_pow, Nat.cast_ofNat] using dyadic_log_variance d V hV hsum


end SphericalRiesz.Localization
