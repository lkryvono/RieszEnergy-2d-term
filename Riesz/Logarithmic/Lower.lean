import Riesz.Logarithmic.Reference
import Riesz.PowerLimit
import Riesz.Asymptotics.SphericalEnergy

/-! Logarithmic energy on the sphere, with the ordered-pair convention of Theorem 1.1. -/

noncomputable section

open MeasureTheory

namespace SphericalRiesz

/-- The all-count lower bound includes the exact coefficient of the `N log N` term. -/
theorem log_energy_lower (d : ℕ) (hd : 2 ≤ d) (N : ℕ) :
    V d 0 * (N : ℝ) ^ 2 - (N : ℝ) / d * Real.log N -
      Problem1.part5_energy_constants_log d * (N : ℝ) ≤ 𝓔 d 0 N := by
  rw [continuous_eq_problem1 d 0 hd (by exact_mod_cast (show 0 < d by omega)),
    optimal_eq_problem1]
  exact ((Problem1.part5_energy_lower d hd).2.2.2 N).1

/-- The per-point excess at density one has a lower bound uniform in the point count. -/
theorem normalized_log_energy_lower (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (hN : 0 < N) :
    -Problem1.part5_energy_constants_log d - (1 / (d : ℝ)) * Real.log (ω d) ≤
      (𝓔 d 0 N - V d 0 * (N : ℝ) ^ 2) / N +
        (1 / (d : ℝ)) * Real.log N - (1 / (d : ℝ)) * Real.log (ω d) := by
  have hcount : (0 : ℝ) < N := by exact_mod_cast hN
  have h := log_energy_lower d hd N
  apply sub_le_sub_right
  rw [← sub_le_iff_le_add, le_div_iff₀ hcount]
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  linarith only [h]

/-- Absolute convergence and the Gaussian identity for the finite logarithmic excess. -/
theorem log_gaussian_identity (d : ℕ) (hd : 2 ≤ d) (N : ℕ) (X : Fin N ↪ Sphere d) :
    IntegrableOn (fun t : ℝ =>
      (Problem1.part5_gaussian_discrepancy X t - (N : ℝ) * (1 - Real.exp (-t))) / t)
      (Set.Ioi 0) volume ∧
    energy 0 X - (N : ℝ) ^ 2 * V d 0 = (1 / 2 : ℝ) *
      ∫ t in Set.Ioi (0 : ℝ),
        (Problem1.part5_gaussian_discrepancy X t - (N : ℝ) * (1 - Real.exp (-t))) / t := by
  rw [continuous_eq_problem1 d 0 hd (by exact_mod_cast (show 0 < d by omega)),
    energy_eq_problem1]
  exact Problem1.part5_log_discrepancy_identity d hd N X X.injective

end SphericalRiesz

namespace SphericalRiesz
open MeasureTheory

/-- Scaling the logarithmic Gaussian parameter gives the exact additive log-radius correction. -/
theorem log_rescale_gaussian (D : ℝ → ℝ) (n R E : ℝ) (hn : n ≠ 0) (hR : 0 < R)
    (hint : IntegrableOn (fun t => (D t - n * (1 - Real.exp (-t))) / t) (Set.Ioi 0))
    (hval : E = (1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
      (D t - n * (1 - Real.exp (-t))) / t) :
    IntegrableOn (fun u => (D (u * R ^ 2) / n - 1 + Real.exp (-u)) / u) (Set.Ioi 0) ∧
    E / n + Real.log R = (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ),
      (D (u * R ^ 2) / n - 1 + Real.exp (-u)) / u := by
  let f (t : ℝ) := D t - n * (1 - Real.exp (-t))
  have hfi : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ) * f t) (Set.Ioi 0) := by
    simpa only [f, Real.rpow_neg_one, div_eq_inv_mul] using hint
  have hsi : IntegrableOn (fun u : ℝ => f (u * R ^ 2) / u) (Set.Ioi 0) := by
    simpa only [Real.rpow_neg_one, div_eq_inv_mul] using
      Riesz.Asymptotics.weighted_integrableOn_comp_mul f (-1) (R ^ 2) (sq_pos_of_pos hR) hfi
  have hsv : (∫ u in Set.Ioi (0 : ℝ), f (u * R ^ 2) / u) =
      ∫ t in Set.Ioi (0 : ℝ), f t / t := by
    simpa only [Real.rpow_neg_one, neg_add_cancel, Real.rpow_zero, one_mul, div_eq_inv_mul] using
      Riesz.Asymptotics.weighted_integral_comp_mul f (-1) (R ^ 2) (sq_pos_of_pos hR)
  have he := Problem1.part5_log_pointwise R hR
  have heq : (fun u : ℝ => (D (u * R ^ 2) / n - 1 + Real.exp (-u)) / u) =
      fun u => (f (u * R ^ 2) / u) / n - (Real.exp (-u * R ^ 2) - Real.exp (-u)) / u := by
    funext u
    simp only [f, neg_mul, div_eq_mul_inv]
    linear_combination (1 - Real.exp (-(u * R ^ 2))) * u⁻¹ * (mul_inv_cancel₀ hn)
  rw [heq]
  refine ⟨(hsi.div_const n).sub he.1, ?_⟩
  rw [integral_sub (hsi.div_const n) he.1, integral_div, hsv, hval]
  change _ = (1 / 2 : ℝ) * ((∫ t in Set.Ioi (0 : ℝ), f t / t) / n - _)
  linear_combination -he.2.1

open Riesz.Geometry in
/-- The finite logarithmic excess on the sphere enlarged to density one, with an integrable
Gaussian profile and its full additive correction. -/
theorem log_spherical_scaled_identity (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    (X : Fin N ↪ Sphere d) :
    let x := fun i => (problem1SphereEquiv d).symm (X i)
    let g := fun u => (sphericalGaussianPairProfile d N x u -
      sphericalGaussianBackground d N u + Real.exp (-u)) / u
    IntegrableOn g (Set.Ioi 0) ∧
      (energy 0 X - (N : ℝ)^2 * V d 0) / N + Real.log (sphericalRadius d N) =
        (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), g u := by
  let x := fun i => (problem1SphereEquiv d).symm (X i)
  have hx : (fun i => problem1SphereEquiv d (x i)) = (fun i => X i) :=
    funext fun i => (problem1SphereEquiv d).apply_symm_apply (X i)
  have hp (u : ℝ) := Riesz.Asymptotics.sphericalGaussianDiscrepancy_eq d N hN x u
  simp only [hx] at hp
  have hbase := log_gaussian_identity d hd N X
  have h := log_rescale_gaussian (Problem1.part5_gaussian_discrepancy X) N
    (sphericalRadius d N) _ (Nat.cast_ne_zero.mpr hN.ne') (sphericalRadius_pos d N hN)
    hbase.1 hbase.2
  have heq : (fun u => (Problem1.part5_gaussian_discrepancy X (u * sphericalRadius d N ^ 2) /
      (N : ℝ) - 1 + Real.exp (-u)) / u) = (fun u =>
      (sphericalGaussianPairProfile d N x u - sphericalGaussianBackground d N u + Real.exp (-u)) / u) := by
    funext u
    rw [div_eq_inv_mul (Problem1.part5_gaussian_discrepancy X _), hp]
    ring
  simpa only [heq] using h

end SphericalRiesz


namespace SphericalRiesz
open MeasureTheory

open Riesz.Geometry
open scoped ENNReal

/-- The logarithmic excess equals a nonnegative profile integral plus the signed reference.
The extended integral is finite before it is converted to a real number. -/
theorem log_spherical_raw_identity (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    (hRef : IntegrableOn (logReference (sphericalGaussianBackground d N)) (Set.Ioi 0))
    (X : Fin N ↪ Sphere d) :
    let x := fun i => (problem1SphereEquiv d).symm (X i)
    let mass := ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ *
      ENNReal.ofReal (sphericalGaussianRemainder d N x u)
    mass ≠ ⊤ ∧ (energy 0 X - (N : ℝ)^2 * V d 0) / N + Real.log (sphericalRadius d N) =
      (1 / 2 : ℝ) * (mass.toReal + ∫ u in Set.Ioi (0 : ℝ),
        logReference (sphericalGaussianBackground d N) u) := by
  let x := fun i => (problem1SphereEquiv d).symm (X i)
  let raw (u : ℝ) := u⁻¹ * sphericalGaussianRemainder d N x u
  let ref := logReference (sphericalGaussianBackground d N)
  let signed (u : ℝ) := (sphericalGaussianPairProfile d N x u -
    sphericalGaussianBackground d N u + Real.exp (-u)) / u
  have base : IntegrableOn signed (Set.Ioi 0) ∧
      (energy 0 X - (N : ℝ)^2 * V d 0) / N + Real.log (sphericalRadius d N) =
        (1 / 2 : ℝ) * ∫ u in Set.Ioi (0 : ℝ), signed u :=
    log_spherical_scaled_identity d N hd hN X
  have split (u : ℝ) : signed u = raw u + ref u := by
    dsimp only [signed, raw, ref, logReference, sphericalGaussianRemainder]
    rcases le_total (sphericalGaussianBackground d N u) 1 with hu | hu
    · rw [max_eq_right (sub_nonpos.mpr hu), min_eq_right hu]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hu), min_eq_left hu]
      ring
  have hi : IntegrableOn raw (Set.Ioi 0) := (base.1.sub hRef).congr
    (Filter.Eventually.of_forall fun u => by simp only [split, Pi.sub_apply, add_sub_cancel_right, ref])
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] raw :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mul_nonneg (inv_nonneg.mpr hu.le) (sphericalGaussianRemainder_nonneg d N hd hN x u hu.le)
  have hmass : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ *
      ENNReal.ofReal (sphericalGaussianRemainder d N x u)) =
        ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), raw u) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (ENNReal.ofReal_mul (inv_nonneg.mpr hu.le)).symm
  change _ ≠ ⊤ ∧ _ = (1 / 2 : ℝ) * (_ + ∫ u in Set.Ioi (0 : ℝ), ref u)
  rw [hmass, ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [← integral_add hi (show Integrable ref (volume.restrict (Set.Ioi (0 : ℝ))) from hRef)]
  simpa only [funext split] using base.2

/-- The reference-integrability hypothesis holds at all sufficiently large point counts. -/
theorem eventually_log_spherical_raw_identity (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ X : Fin N ↪ Sphere d,
    let x := fun i => (problem1SphereEquiv d).symm (X i)
    let mass := ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ *
      ENNReal.ofReal (sphericalGaussianRemainder d N x u)
    mass ≠ ⊤ ∧ (energy 0 X - (N : ℝ)^2 * V d 0) / N + Real.log (sphericalRadius d N) =
      (1 / 2 : ℝ) * (mass.toReal + ∫ u in Set.Ioi (0 : ℝ),
        logReference (sphericalGaussianBackground d N) u) := by
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), eventually_integrable_logReference d hd]
    with N hN hRef
  exact log_spherical_raw_identity d N hd hN hRef

end SphericalRiesz
