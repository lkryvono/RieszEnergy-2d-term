import Riesz.Logarithmic.Grid
import Riesz.Logarithmic.Stationary
import Riesz.Logarithmic.Cube
import Riesz.Logarithmic.Reference
import Riesz.Stationary.PositiveWindowConvergence
import Riesz.Stationary.GridEnergyPositive

noncomputable section
open MeasureTheory Set RieszShowcase Riesz.Negative Riesz.Stationary
open scoped ENNReal
namespace SphericalRiesz.LogCube

/-- Every translated restricted Gaussian section is bounded by the full-space Gaussian mass. -/
private theorem cube_gaussian_le (d m : ℕ) (t : ℝ) (ht : 0 < t) (x : Rd d) :
    (∫ b, Real.exp (-t * ‖x-b‖^2) ∂volume.restrict (cube d (m : ℝ))) ≤ B d t := by
  have eqfull : (∫ b : Rd d, Real.exp (-t * ‖x-b‖^2)) = B d t := by
    simp_rw [norm_sub_rev x]
    rw [integral_sub_right_eq_self (fun b : Rd d => Real.exp (-t * ‖b‖^2)) x,
      GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
    simp only [B, Rd, finrank_euclideanSpace_fin]
  have hi : Integrable (fun b : Rd d => Real.exp (-t * ‖x-b‖^2)) volume :=
    Integrable.of_integral_ne_zero (eqfull.trans_ne
      (Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _).ne')
  exact (setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)).trans_eq eqfull

private theorem tupleGaussianSum_ge_count (d n : ℕ) (x : Fin n → Rd d) (t : ℝ) :
    (n : ℝ) ≤ tupleGaussianSum d n t x := by
  classical
  rw [tupleGaussianSum, ← Finset.univ_product_univ, Finset.sum_product]
  calc
    (n : ℝ) = ∑ i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Real.exp_zero] using (Finset.single_le_sum (f := fun j : Fin n => Real.exp (-t * ‖x i - x j‖^(2 : ℕ)))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i))

private theorem tupleProfile_bounds (d m : ℕ) (hd : 0 < d) (x : Fin (m^d) → Rd d)
    (t : ℝ) (ht : 0 < t) :
    -((m : ℝ)^d) ≤ (tupleGaussianExpression d m (t,x) - (m : ℝ)^d * (1-Real.exp (-t))) / t ∧
    -(2 * (m : ℝ)^d * B d t / t) ≤
      (tupleGaussianExpression d m (t,x) - (m : ℝ)^d * (1-Real.exp (-t))) / t := by
  have hn : 0 ≤ (m : ℝ)^d := by positivity
  have hpos : 0 ≤ tupleGaussianExpression d m (t,x) :=
    (Riesz.Analysis.gaussian_signed_quadratic_nonneg t ht (tupleDiscrepancy d m x)).trans_eq
      (tupleGaussian_signedDiscrepancy_eq d m hd t ht.le x)
  have hlin : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  constructor
  · apply (le_div_iff₀ ht).2
    linarith only [hpos, mul_le_mul_of_nonneg_left hlin hn]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin (m^d)) _ => cube_gaussian_le d m t ht (x i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hsum
  have hdiag := tupleGaussianSum_ge_count d (m^d) x t
  rw [Nat.cast_pow] at hdiag
  have hbg := integral_nonneg_of_ae (μ := (volume.restrict (cube d (m:ℝ))).prod (volume.restrict (cube d (m:ℝ))))
    (ae_of_all _ (fun p : Rd d × Rd d => (Real.exp_pos (-t*‖p.1-p.2‖^2)).le))
  rw [← neg_div, div_le_div_iff_of_pos_right ht, tupleGaussianExpression]
  linarith only [hdiag, hsum, hbg, mul_nonneg hn (Real.exp_pos (-t)).le]
private def profileAllowance (d m : ℕ) (t : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => (m : ℝ)^d) t +
    (Ioi (1 : ℝ)).indicator (fun v => 2*(m : ℝ)^d * Real.pi^((d:ℝ)/2) * v^(-((d:ℝ)/2)-1)) t

private theorem integrable_profileAllowance (d m : ℕ) (hd : 0 < d) :
    Integrable (profileAllowance d m) volume := by
  have hh : IntegrableOn (fun _ : ℝ => (m : ℝ)^d) (Ioc (0 : ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have ht : IntegrableOn (fun v : ℝ => 2*(m : ℝ)^d * Real.pi^((d:ℝ)/2) * v^(-((d:ℝ)/2)-1)) (Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by linarith [(Nat.cast_pos.mpr hd : (0:ℝ) < d)] :
    -((d:ℝ)/2)-1 < -1) zero_lt_one).const_mul (2*(m : ℝ)^d * Real.pi^((d:ℝ)/2))
  exact (hh.integrable_indicator measurableSet_Ioc).add (ht.integrable_indicator measurableSet_Ioi)

private theorem logTupleProfile_add_nonneg (d m : ℕ) (hd : 0 < d)
    (x : Fin (m^d) → Rd d) (t : ℝ) (ht : 0 < t) :
    0 ≤ logTupleProfile d m x t + profileAllowance d m t := by
  have hbounds := tupleProfile_bounds d m hd x t ht
  by_cases hs : t ≤ 1
  · rw [profileAllowance, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,hs⟩),
      indicator_of_notMem (show t ∉ Ioi (1:ℝ) from not_lt.mpr hs), add_zero]
    change 0 ≤ (tupleGaussianExpression d m (t,x) - (m : ℝ)^d * (1-Real.exp (-t))) / t + _
    linarith only [hbounds.1]
  have htail : B d t / t = Real.pi^((d:ℝ)/2) * t^(-((d:ℝ)/2)-1) := by
    rw [B, Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg ht.le,
      ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add ht]
    congr 2
  rw [profileAllowance, indicator_of_notMem (show t ∉ Ioc (0:ℝ) 1 from fun h => hs h.2),
    indicator_of_mem (show t ∈ Ioi (1:ℝ) from lt_of_not_ge hs), zero_add]
  rw [mul_div_assoc, htail] at hbounds
  change 0 ≤ _ + _
  dsimp only [logTupleProfile]
  linarith only [hbounds.2]

private theorem measurable_logTupleProfile (d m : ℕ) :
    Measurable (fun p : ℝ × (Fin (m^d) → Rd d) => logTupleProfile d m p.2 p.1) :=
  ((tupleGaussianExpression_stronglyMeasurable d m).measurable.sub
    (measurable_const.mul (measurable_const.sub (Real.measurable_exp.comp measurable_fst.neg)))).div
    measurable_fst
/-- A finite expected cube energy controls the absolute joint scale integral even for laws
without separation. The allowance depends only on scale and the side of the cube. -/
private theorem integrable_logTupleProfile_prod (d m : ℕ) (hd : 0 < d)
    (Qcell : Measure (Fin (m^d) → Rd d)) [IsProbabilityMeasure Qcell]
    (hE : Integrable (energy d m) Qcell)
    (hfixed : ∀ᵐ x ∂Qcell, IntegrableOn (logTupleProfile d m x) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), logTupleProfile d m x t) = 2 * energy d m x) :
    Integrable (fun p : ℝ × (Fin (m^d) → Rd d) => logTupleProfile d m p.2 p.1)
      ((volume.restrict (Ioi 0)).prod Qcell) := by
  let F (p : ℝ × (Fin (m^d) → Rd d)) := logTupleProfile d m p.2 p.1
  let G (p : ℝ × (Fin (m^d) → Rd d)) := F p + profileAllowance d m p.1
  have hi : IntegrableOn (profileAllowance d m) (Ioi 0) :=
    (integrable_profileAllowance d m hd).integrableOn
  have hL := hi.comp_fst Qcell
  have hm : AEStronglyMeasurable G ((volume.restrict (Ioi 0)).prod Qcell) :=
    (measurable_logTupleProfile d m).aestronglyMeasurable.add hL.aestronglyMeasurable
  have hG : Integrable G ((volume.restrict (Ioi 0)).prod Qcell) := by
    apply (integrable_prod_iff' hm).2
    constructor
    · exact hfixed.mono fun x hx => hx.1.add hi
    · apply ((hE.const_mul 2).add (integrable_const (∫ t in Ioi (0:ℝ), profileAllowance d m t))).congr
      filter_upwards [hfixed] with x hx
      have hnorm : (∫ t in Ioi (0:ℝ), ‖G (t,x)‖) =
          ∫ t in Ioi (0:ℝ), logTupleProfile d m x t + profileAllowance d m t := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.norm_of_nonneg (logTupleProfile_add_nonneg d m hd x t ht)
      rw [hnorm, integral_add hx.1 hi, hx.2]
      rfl
  exact (hG.sub hL).congr (Filter.Eventually.of_forall fun p => add_sub_cancel_right _ _)
private theorem logTupleProfile_expected (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (Qcell : Measure (Fin (m^d) → Rd d)) (hQ : TupleBalancedAdmissible d m Qcell)
    (t : ℝ) (ht : 0 < t) :
    (∫ x, logTupleProfile d m x t ∂Qcell) = (m:ℝ)^d *
      (t⁻¹*(gaussianRemainder d (randomShiftGridLaw d m Qcell) t).toReal +
        SphericalRiesz.logReference (B d) t) := by
  letI : IsProbabilityMeasure Qcell := hQ.1
  let P := randomShiftGridLaw d m Qcell
  have hG := tupleGaussian_signedDiscrepancy_integrable d m hd t ht.le Qcell
  have heq (x : Fin (m^d) → Rd d) : tupleGaussianExpression d m (t,x) =
      Riesz.Analysis.signedKernelQuadratic (fun a b : Rd d => Real.exp (-t * ‖a-b‖^2))
        (tupleDiscrepancy d m x) := (tupleGaussian_signedDiscrepancy_eq d m hd t ht.le x).symm
  have hc := Q_randomShiftGridLaw_signedGaussian_covariance d m hd hm Qcell hQ t ht
  have hrem := gaussianRemainder_toReal_sub_B d P (randomShiftGridLaw_admissible d m hm Qcell hQ)
    t ht (Q_randomShiftGridLaw_ne_top d m hm Qcell hQ t ht)
  have he : (∫ x, Riesz.Analysis.signedKernelQuadratic
      (fun a b : Rd d => Real.exp (-t * ‖a-b‖^2)) (tupleDiscrepancy d m x) ∂Qcell) =
      (m : ℝ)^d * ((Q d P t).toReal + 1 - B d t) := by
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d).ne', one_mul]
  simp only [logTupleProfile, heq]
  rw [integral_div, integral_sub hG (integrable_const _), integral_const, probReal_univ, one_smul,
    he, SphericalRiesz.logReference, div_eq_mul_inv]
  change _ = (m:ℝ)^d * (t⁻¹*(gaussianRemainder d P t).toReal + _)
  linear_combination (m:ℝ)^d * t⁻¹ * hrem
/-- Fubini converts the exact tuple identity into the exact stationary Gaussian mass of the
randomly shifted, independently filled grid. -/
private theorem log_grid_energy_of_fixed (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (Qcell : Measure (Fin (m^d) → Rd d)) (hQ : TupleBalancedAdmissible d m Qcell)
    (hE : Integrable (energy d m) Qcell)
    (hfixed : ∀ᵐ x ∂Qcell, IntegrableOn (logTupleProfile d m x) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), logTupleProfile d m x t) = 2 * energy d m x) :
    let mass := ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ *
      gaussianRemainder d (randomShiftGridLaw d m Qcell) t
    mass ≠ ∞ ∧ (∫ x, energy d m x ∂Qcell) / (m:ℝ)^d =
      (1/2:ℝ) * (mass.toReal + ∫ t in Ioi (0:ℝ), SphericalRiesz.logReference (B d) t) := by
  letI : IsProbabilityMeasure Qcell := hQ.1
  let P := randomShiftGridLaw d m Qcell
  let raw (t : ℝ) := t⁻¹ * (gaussianRemainder d P t).toReal
  let ref := SphericalRiesz.logReference (B d)
  let n := (m:ℝ)^d
  have hn : n ≠ 0 := (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d).ne'
  have hd' : 0 < d := by omega
  have hj := integrable_logTupleProfile_prod d m hd' Qcell hE hfixed
  have href : IntegrableOn ref (Ioi 0) := SphericalRiesz.integrable_logReference_B d hd
  have hai : IntegrableOn (fun t => raw t + ref t) (Ioi 0) := by
    apply (hj.integral_prod_left.div_const n).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change (∫ x, logTupleProfile d m x t ∂Qcell) / n = raw t + ref t
    rw [logTupleProfile_expected d m hd' hm Qcell hQ t ht]
    exact mul_div_cancel_left₀ _ hn
  have hi : IntegrableOn raw (Ioi 0) := (hai.sub href).congr
    (Filter.Eventually.of_forall fun t => add_sub_cancel_right _ _)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] raw :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (inv_nonneg.mpr ht.le) ENNReal.toReal_nonneg
  have hmass : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal t⁻¹ * gaussianRemainder d P t) =
      ENNReal.ofReal (∫ t in Ioi (0:ℝ), raw t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hf : gaussianRemainder d P t ≠ ⊤ :=
      ne_top_of_le_ne_top (Q_randomShiftGridLaw_ne_top d m hm Qcell hQ t ht) tsub_le_self
    dsimp only [raw]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ENNReal.ofReal_toReal hf]
  have hsum : n * ((∫ t in Ioi (0:ℝ), raw t) + ∫ t in Ioi (0:ℝ), ref t) =
      2 * ∫ x, energy d m x ∂Qcell := by
    calc
      _ = ∫ t in Ioi (0:ℝ), ∫ x, logTupleProfile d m x t ∂Qcell := by
        rw [← integral_add hi (show Integrable ref (volume.restrict (Ioi (0:ℝ))) from href),
          ← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          (logTupleProfile_expected d m hd' hm Qcell hQ t ht).symm)
      _ = ∫ x, (∫ t in Ioi (0:ℝ), logTupleProfile d m x t) ∂Qcell := by
        rw [← integral_prod _ hj, integral_prod_symm _ hj]
      _ = _ := by rw [integral_congr_ae (hfixed.mono fun x hx => hx.2), integral_const_mul]
  change _ ≠ ∞ ∧ _ / n = (1/2:ℝ)*(_ + ∫ t in Ioi (0:ℝ), ref t)
  rw [hmass, ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]
  exact ⟨ENNReal.ofReal_ne_top, (div_eq_iff hn).2 (by linarith only [hsum])⟩
/-- Any balanced cube law of integrable logarithmic energy induces an admissible stationary law
with exactly the same corrected energy density. -/
theorem log_grid_energy (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (Qcell : Measure (Fin (m^d) → Rd d)) (hQ : TupleBalancedAdmissible d m Qcell)
    (hE : Integrable (energy d m) Qcell) :
    let mass := Riesz.Asymptotics.logStationaryMass d (randomShiftGridLaw d m Qcell)
    mass ≠ ∞ ∧ (∫ x, energy d m x ∂Qcell) / (m:ℝ)^d =
      (1/2:ℝ) * (mass.toReal + ∫ t in Ioi (0:ℝ), SphericalRiesz.logReference (B d) t) :=
  log_grid_energy_of_fixed d m hd hm Qcell hQ hE
    (hQ.2.1.mono fun x hx => integral_logTupleProfile d m hd hm x hx.1 hx.2)

/-- The stationary variational infimum supplies a lower bound independent of the cube size. -/
theorem stationary_le_cube_density (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) {r : ℝ}
    (hr : r ∈ energyValues d m) :
    (1/2:ℝ) * ((Riesz.Asymptotics.logStationaryInf d).toReal +
      ∫ t in Ioi (0:ℝ), SphericalRiesz.logReference (B d) t) ≤ r / (m:ℝ)^d := by
  obtain ⟨Qcell, hQ, hE, rfl⟩ := hr
  have he := log_grid_energy d m hd hm Qcell hQ hE
  have hle : Riesz.Asymptotics.logStationaryInf d ≤
      Riesz.Asymptotics.logStationaryMass d (randomShiftGridLaw d m Qcell) :=
    sInf_le (show _ ∈ {a | ∃ P : ConfigurationLaw d, Admissible d P ∧
      a = Riesz.Asymptotics.logStationaryMass d P} from
        ⟨_, randomShiftGridLaw_admissible d m hm Qcell hQ, rfl⟩)
  rw [he.2]
  linarith only [ENNReal.toReal_mono he.1 hle]
/-- The logarithmic balanced-cube energy has a thermodynamic limit for all integer side lengths. -/
theorem cube_density_tendsto (d : ℕ) (hd : 2 ≤ d) :
    Filter.Tendsto (fun m : ℕ => bLog d m / (m : ℝ)^d) Filter.atTop (nhds (bStar d)) :=
  density_limit_of_stability d hd fun m hm _ hr =>
    (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) d)).mp
      (stationary_le_cube_density d m hd hm hr)

/-- The corrected stationary infimum is bounded above by the finite-cube limit. -/
theorem stationary_le_bStar (d : ℕ) (hd : 2 ≤ d) :
    (1/2:ℝ) * ((Riesz.Asymptotics.logStationaryInf d).toReal +
      ∫ t in Ioi (0:ℝ), SphericalRiesz.logReference (B d) t) ≤ bStar d := by
  apply le_csInf ⟨_,(show _ ∈ densityValues d (bLog d) from ⟨1, le_rfl, rfl⟩)⟩
  rintro z ⟨m, hm, rfl⟩
  have hv := pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d
  apply (le_div_iff₀ hv).2
  exact le_csInf ⟨_, unit_tiling_mem d m hd⟩ fun _ hr =>
    (le_div_iff₀ hv).mp (stationary_le_cube_density d m hd hm hr)

end SphericalRiesz.LogCube
