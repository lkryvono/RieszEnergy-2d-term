import Riesz.Logarithmic.Optimal
import Riesz.Logarithmic.Cube
import Riesz.Logarithmic.SpherePair
import Riesz.Negative.SphericalEnergyComparison

/-! Ordered logarithmic energy of physical tuples on the enlarged sphere. -/

noncomputable section

open MeasureTheory Filter Riesz.Geometry Riesz.Negative
open RieszShowcase (Rd)
open scoped ENNReal Topology

namespace SphericalRiesz

theorem log_scaled_tuple_sum (d N : ℕ) (X : Fin N ↪ Sphere d) (R : ℝ) (hR : 0 < R) :
    (∑ i : Fin N, ∑ j : Fin N, LogCube.logKernel (d+1) (R • (X i).val) (R • (X j).val)) =
      energy 0 X - (N : ℝ) * ((N : ℝ) - 1) * Real.log R := by
  classical
  let k (i j : Fin N) := if i = j then 0 else Problem1.kernel d 0 (X i) (X j)
  have hp (i j : Fin N) : LogCube.logKernel (d+1) (R • (X i).val) (R • (X j).val) =
      k i j - Real.log R + (if i = j then Real.log R else 0) := by
    by_cases hij : i = j
    · subst j
      simp [k]
    have hxy : X i ≠ X j := X.injective.ne hij
    have hz : ‖(X i).val - (X j).val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hxy (Subtype.ext h)))
    have ht : dist (X i) (X j) = ‖(X i).val - (X j).val‖ := dist_eq_norm (X i).val (X j).val
    simp [LogCube.logKernel, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.log_mul hR.ne' hz, k, hij, Problem1.kernel, ht]
    ring
  have hsum : (∑ i, ∑ j, k i j) = Problem1.finiteEnergy 0 X := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [k, h]
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hsum, energy_eq_problem1]
  ring

theorem log_spherical_tuple_discrepancy (d N : ℕ) (R : ℝ) (hR : 0 < R)
    (X : Fin N ↪ Sphere d) (ν : Measure (Rd (d+1)))
    (hsec : ∀ i, (∫ z, LogCube.logKernel (d+1) (R • (X i).val) z ∂ν) =
       (N : ℝ) * (V d 0 - Real.log R))
    (hbg : (∫ p : Rd (d+1) × Rd (d+1), LogCube.logKernel (d+1) p.1 p.2 ∂ν.prod ν) =
      (N : ℝ)^2 * (V d 0 - Real.log R)) :
    let x := fun i => R • (X i).val
    tupleDiscrepancyCross (d+1) N N ν ν (LogCube.logKernel (d+1)) (x,x) =
      energy 0 X - (N : ℝ)^2 * V d 0 + N * Real.log R := by
  dsimp only
  have hflip (i : Fin N) : (∫ z, LogCube.logKernel (d+1) z (R • (X i).val) ∂ν) =
      (N : ℝ) * (V d 0 - Real.log R) := by
    rw [← hsec i]
    apply integral_congr_ae
    exact ae_of_all _ fun z => congrArg (fun t => -Real.log t) (norm_sub_rev _ _)
  simp only [tupleDiscrepancyCross, integral_tupleCounting, hsec, hflip, hbg,
    log_scaled_tuple_sum d N X R hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem log_physical_tuple_lower_of_potential (d N : ℕ) (R : ℝ) (hR : 0 < R)
    (x : Fin N → Rd (d+1)) (hinj : Function.Injective x) (hnorm : ∀ i, ‖x i‖ = R)
    (ν : Measure (Rd (d+1)))
    (hsec : ∀ i, (∫ z, LogCube.logKernel (d+1) (x i) z ∂ν) = (N : ℝ) * (V d 0 - Real.log R))
    (hbg : (∫ p : Rd (d+1) × Rd (d+1), LogCube.logKernel (d+1) p.1 p.2 ∂ν.prod ν) =
      (N : ℝ)^2 * (V d 0 - Real.log R)) :
    𝓔 d 0 N - (N : ℝ)^2 * V d 0 + N * Real.log R ≤
      tupleDiscrepancyCross (d+1) N N ν ν (LogCube.logKernel (d+1)) (x,x) := by
  let X := (logConfigurationEquiv d N).symm
    (negativeNormalizeSphereConfiguration d N R hR x hinj hnorm)
  have hr : (fun i => R • (X i).val) = x :=
    negativeNormalizeSphereConfiguration_recover d N R hR x hinj hnorm
  have hs (i : Fin N) := congrFun hr i
  have he := log_spherical_tuple_discrepancy d N R hR X ν
    (fun i => by simpa only [hs i] using hsec i) hbg
  dsimp only at he
  rw [hr] at he
  rw [he, optimal_eq_problem1, energy_eq_problem1]
  exact add_le_add_left (sub_le_sub_right
    (csInf_le (Problem1.energyValueSet_bddBelow d N 0).2
      (show Problem1.finiteEnergy 0 X ∈ Problem1.energyValueSet d 0 N from
        ⟨⟨X, X.injective⟩, rfl⟩)) _) _

theorem count_mul_normalized_log_energy (d N : ℕ) (hN : 0 < N) :
    (N : ℝ) * logNormalizedEnergy d N = 𝓔 d 0 N - (N : ℝ)^2 * V d 0 +
      N * Real.log (sphericalRadius d N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [sphericalRadius, Real.log_rpow (div_pos hn (sphericalArea_pos d)),
    Real.log_div hn.ne' (sphericalArea_pos d).ne', logNormalizedEnergy, omega_eq]
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hn.ne']
  ring

/-- The physical centered energy of every actual spherical tuple bounds the optimal
energy with its ordered-pair logarithmic dilation correction. -/
theorem log_physical_tuple_optimal_le (d N : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R)
    (hRN : R^d * RieszShowcase.omega d = (N : ℝ))
    (x : Fin N → Rd (d+1)) (hinj : Function.Injective x) (hnorm : ∀ i, ‖x i‖ = R) :
    let ν : Measure (Rd (d+1)) := negativeSphericalBackground d R
    𝓔 d 0 N - (N : ℝ)^2 * V d 0 + N * Real.log R ≤
      tupleDiscrepancyCross (d+1) N N ν ν (LogCube.logKernel (d+1)) (x,x) :=
  log_physical_tuple_lower_of_potential d N R hR x hinj hnorm _
    (fun i => (LogSpherePair.section_of_norm d N hd R hR hRN (x i) (hnorm i)).2)
    (LogSpherePair.prod_value d N hd R hR hRN)

/-- Averaging physical tuples over any probability law gives an upper bound on
the normalized optimal energy. The law need only be supported on admissible tuples. -/
theorem log_physical_law_optimal_le (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    (Q : Measure (Fin N → Rd (d+1))) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, ‖x i‖ = sphericalRadius d N)
    (hi : Integrable (fun x => let ν : Measure (Rd (d+1)) :=
                negativeSphericalBackground d (sphericalRadius d N)
              tupleDiscrepancyCross (d+1) N N ν ν (LogCube.logKernel (d+1)) (x,x)) Q) :
    let ν : Measure (Rd (d+1)) := negativeSphericalBackground d (sphericalRadius d N)
    (N : ℝ) * logNormalizedEnergy d N ≤
      ∫ x, tupleDiscrepancyCross (d+1) N N ν ν (LogCube.logKernel (d+1)) (x,x) ∂Q := by
  let R := sphericalRadius d N
  have hRN : R^d * RieszShowcase.omega d = (N : ℝ) := by
    rw [show R^d = _ from sphericalRadius_pow_dimension d N (by omega),
      div_mul_cancel₀ _ (sphericalArea_pos d).ne']
  have hp := integral_mono_ae (integrable_const ((N : ℝ) * logNormalizedEnergy d N)) hi
    (hQ.mono fun x hx => (count_mul_normalized_log_energy d N hN).le.trans
      (log_physical_tuple_optimal_le d N hd R (sphericalRadius_pos d N hN) hRN x hx.1 hx.2))
  simpa only [integral_const, probReal_univ, one_smul] using hp

end SphericalRiesz
