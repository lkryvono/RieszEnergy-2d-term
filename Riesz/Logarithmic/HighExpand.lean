import Riesz.Logarithmic.WindowMeasures
import Riesz.Logarithmic.SignedRepresentation
import Riesz.Logarithmic.NeutralTail
import Riesz.Analysis.NegativeGaussian
import Riesz.Stationary.GaussianMoments

/-! Gaussian bilinear expansion of the mass-corrected logarithmic window. -/
noncomputable section
open MeasureTheory Filter Set RieszShowcase Riesz.Analysis Riesz.Stationary Riesz.Configuration
open scoped ENNReal Topology CompactlySupported

namespace SphericalRiesz.Localization

def windowGaussian (d : ℕ) (t : ℝ) (a b : Measure (Rd d)) : ℝ :=
  ∫ p : Rd d × Rd d, Real.exp (-t * ‖p.1-p.2‖^2) ∂a.prod b

theorem windowGaussian_symm (d : ℕ) (t : ℝ) (a b : Measure (Rd d)) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    windowGaussian d t a b = windowGaussian d t b a := gaussian_bilinear_symm t a b

private theorem gaussian_add_left (d : ℕ) (t : ℝ) (ht : 0 < t) (a b c : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
    windowGaussian d t (a+b) c = windowGaussian d t a c + windowGaussian d t b c := by
  rw [windowGaussian, Measure.add_prod, integral_add_measure
    (integrable_gaussian_prod_measure t ht.le a c) (integrable_gaussian_prod_measure t ht.le b c)]
  rfl

private theorem gaussian_add_right (d : ℕ) (t : ℝ) (ht : 0 < t) (a b c : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
    windowGaussian d t a (b+c) = windowGaussian d t a b + windowGaussian d t a c := by
  rw [windowGaussian_symm d t a (b+c), gaussian_add_left d t ht, windowGaussian_symm d t b a,
    windowGaussian_symm d t c a]

private theorem gaussian_smul_left (d : ℕ) (t : ℝ) (a b : Measure (Rd d))
    [IsFiniteMeasure b] (r : ℝ≥0∞) :
    windowGaussian d t (r • a) b = r.toReal * windowGaussian d t a b := by
  simp only [windowGaussian, Measure.prod_smul_left, integral_smul_measure, smul_eq_mul]

private theorem finite_smul_ofReal (d : ℕ) (a : Measure (Rd d)) [IsFiniteMeasure a] (r : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal r • a) :=
  ⟨by simpa [Measure.smul_apply, smul_eq_mul] using
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top a univ)⟩

private theorem gaussian_smul_right (d : ℕ) (t : ℝ) (a b : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] (r : ℝ) :
    windowGaussian d t a (ENNReal.ofReal r • b) =
      (ENNReal.ofReal r).toReal * windowGaussian d t a b := by
  letI := finite_smul_ofReal d b r
  rw [windowGaussian_symm, gaussian_smul_left, windowGaussian_symm d t b a]

/-- Algebraic expansion using the positive and negative parts of the scalar correction. -/
theorem gaussian_signed_split (d : ℕ) (t : ℝ) (ht : 0 < t) (a b c : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] (D : ℝ) :
    differenceKernelQuadratic (fun x y : Rd d => Real.exp (-t*‖x-y‖^2))
      (a + ENNReal.ofReal (-D) • c) (b + ENNReal.ofReal D • c) =
    windowGaussian d t a a - 2*windowGaussian d t a b + windowGaussian d t b b -
      2*D*(windowGaussian d t a c - windowGaussian d t b c) + D^2*windowGaussian d t c c := by
  letI := finite_smul_ofReal d c (-D)
  letI := finite_smul_ofReal d c D
  change windowGaussian d t _ _ - 2*windowGaussian d t _ _ + windowGaussian d t _ _ = _
  simp only [gaussian_add_left d t ht, gaussian_add_right d t ht, gaussian_smul_left,
    gaussian_smul_right, windowGaussian_symm d t c a, windowGaussian_symm d t c b]
  rcases le_total 0 D with h | h
  · simp only [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h), ENNReal.toReal_zero, ENNReal.toReal_ofReal h]
    ring
  · simp only [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, ENNReal.toReal_ofReal (neg_nonneg.mpr h)]
    ring

theorem windowGaussian_eq_lintegral (d : ℕ) (t : ℝ) (ht : 0 < t) (a b : Measure (Rd d))
    [IsFiniteMeasure a] [IsFiniteMeasure b] :
    windowGaussian d t a b = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(t*‖y-x‖^2))) ∂b ∂a).toReal := by
  rw [windowGaussian, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => (Real.exp_pos _).le)
    (integrable_gaussian_prod_measure t ht.le a b).aestronglyMeasurable]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [neg_mul, norm_sub_rev]

theorem windowGaussian_cutoff (d : ℕ) (φ : C_c(Rd d, ℝ)) (t : ℝ) (ht : 0 < t)
    (a b : Measure (Rd d)) [IsFiniteMeasureOnCompacts a] [IsFiniteMeasureOnCompacts b] :
    windowGaussian d t (cutoffMeasure d a φ) (cutoffMeasure d b φ) =
      (∫⁻ x, ∫⁻ y, compactGaussianWindowKernel d φ t (x,y) ∂b ∂a).toReal := by
  have h := lintegral_gaussian_cutoff_product_eq d φ t a b
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _
    (measurable_compactGaussianWindowKernel d φ t).aemeasurable] at h
  rw [windowGaussian_eq_lintegral d t ht]
  apply congrArg ENNReal.toReal
  simpa only [norm_sub_rev, neg_mul] using h

theorem windowGaussian_cutoff_diag (d : ℕ) (φ : C_c(Rd d, ℝ)) (hφ : ∀ x, 0 ≤ φ x)
    (t : ℝ) (ht : 0 < t) (η : CountingConfiguration d) (hs : IsSimpleConfiguration d η.val) :
    windowGaussian d t (cutoffMeasure d η.val φ) (cutoffMeasure d η.val φ) - (∫ x, (φ x)^2 ∂η.val) =
      (∫⁻ x, ∫⁻ y, offSiteGaussianWindowKernel d φ t (x,y) ∂η.val ∂η.val).toReal := by
  let A := ∫ x, (φ x)^2 ∂η.val
  have hi : Integrable (fun x => (φ x)^2) η.val := by
    rw [show (fun x => (φ x)^2) = ⇑(φ*φ) by funext x; rw [CompactlySupportedContinuousMap.mul_apply, pow_two]]
    exact (φ*φ).integrable
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hdiag : (∫⁻ x, compactGaussianWindowKernel d φ t (x,x) ∂η.val) = ENNReal.ofReal A := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr
    intro x
    simp [compactGaussianWindowKernel, pow_two, ENNReal.ofReal_mul (hφ x)]
  have h := simple_pair_lintegral_eq_diagonal_add_offsite d η.val hs
    (compactGaussianWindowKernel d φ t) (measurable_compactGaussianWindowKernel d φ t)
  rw [hdiag] at h
  change _ = ENNReal.ofReal A +
    ∫⁻ x, ∫⁻ y, offSiteGaussianWindowKernel d φ t (x,y) ∂η.val ∂η.val at h
  have htotal : (∫⁻ x, ∫⁻ y, compactGaussianWindowKernel d φ t (x,y) ∂η.val ∂η.val) ≠ ∞ := by
    rw [← lintegral_prod _ (measurable_compactGaussianWindowKernel d φ t).aemeasurable,
      ← lintegral_gaussian_cutoff_product_eq]
    apply ne_top_of_le_ne_top (b := ∫⁻ _ : Rd d × Rd d, (1:ℝ≥0∞)
      ∂(cutoffMeasure d η.val φ : Measure (Rd d)).prod (cutoffMeasure d η.val φ))
      (by simp)
    exact lintegral_mono fun p => (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))).trans_eq ENNReal.ofReal_one
  rw [windowGaussian_cutoff d φ t ht, h, ENNReal.toReal_add ENNReal.ofReal_ne_top
    ((ENNReal.add_ne_top.mp (h ▸ htotal)).2), ENNReal.toReal_ofReal hA]
  change A + _ - A = _
  ring

/-- The actual window's Gaussian quadratic with the discrete diagonal removed. -/
theorem actualWindow_gaussian_minus_diagonal (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (L : ℝ) (hL : 0 < L) (η : CountingConfiguration d)
    (hs : IsSimpleConfiguration d η.val) (t : ℝ) (ht : 0 < t) :
    let φ := angularScaledCompactWindow d χ L hL
    let ψ := logCorrectionDensity d h L hL
    let a : Measure (Rd d) := cutoffMeasure d η.val φ
    let b : Measure (Rd d) := cutoffMeasure d volume φ
    let c : Measure (Rd d) := cutoffMeasure d volume ψ
    let D := logWindowDiscrepancy d χ L η
    let G := fun (μ ν : Measure (Rd d)) => (∫⁻ x, ∫⁻ y,
      ENNReal.ofReal (Real.exp (-(t*‖y-x‖^2))) ∂ν ∂μ).toReal
    signedKernelQuadratic (fun x y : Rd d => Real.exp (-t*‖x-y‖^2))
        (negativeR1ScaledInput d χ h L hL η) - (∫ x, (φ x)^2 ∂η.val) =
      (∫⁻ x, ∫⁻ y, offSiteGaussianWindowKernel d φ t (x,y) ∂η.val ∂η.val).toReal -
        2 * (∫⁻ x, ∫⁻ y, compactGaussianWindowKernel d φ t (x,y) ∂volume ∂η.val).toReal +
        (∫⁻ x, ∫⁻ y, compactGaussianWindowKernel d φ t (x,y) ∂volume ∂volume).toReal -
        2 * D * (G a c - G b c) + D^2 * G c c := by
  let φ := angularScaledCompactWindow d χ L hL
  let ψ := logCorrectionDensity d h L hL
  let a := cutoffMeasure d η.val φ
  let b := cutoffMeasure d volume φ
  let c := cutoffMeasure d volume ψ
  let D := logWindowDiscrepancy d χ L η
  dsimp only
  rw [← Window.window_signed d χ h L hL η, Neutral.signedGaussian_of_sub d t ht.le]
  have he := gaussian_signed_split d t ht a b c D
  change differenceKernelQuadratic _ ((Window.positiveWindow d φ ψ η : Measure (Rd d)))
    ((Window.negativeWindow d φ ψ η : Measure (Rd d))) - _ = _
  rw [show differenceKernelQuadratic (fun x y : Rd d => Real.exp (-t*‖x-y‖^2))
       ((Window.positiveWindow d φ ψ η : Measure (Rd d))) ((Window.negativeWindow d φ ψ η : Measure (Rd d))) =
       _ from he]
  have hdiag := windowGaussian_cutoff_diag d φ (fun x => hχ _) t ht η hs
  have hab := windowGaussian_cutoff d φ t ht η.val volume
  have hbb := windowGaussian_cutoff d φ t ht volume volume
  have hac := windowGaussian_eq_lintegral d t ht a c
  have hbc := windowGaussian_eq_lintegral d t ht b c
  have hcc := windowGaussian_eq_lintegral d t ht c c
  change windowGaussian d t a a - 2 * windowGaussian d t a b + windowGaussian d t b b -
    2*D*(windowGaussian d t a c - windowGaussian d t b c) + D^2*windowGaussian d t c c -
    (∫ x, (φ x)^2 ∂η.val) = _
  rw [show windowGaussian d t a b = _ from hab, show windowGaussian d t b b = _ from hbb,
    hac, hbc, hcc]
  linear_combination hdiag

end SphericalRiesz.Localization
