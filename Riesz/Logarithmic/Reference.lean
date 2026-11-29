import Riesz.Asymptotics.SphericalReference
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open Filter MeasureTheory Set RieszShowcase Riesz.Geometry Riesz.Asymptotics
open Riesz.Stationary
open scoped Topology

namespace SphericalRiesz

/-- The signed scalar term left over after subtracting the nonnegative Gaussian remainder. -/
def logReference (background : ℝ → ℝ) (u : ℝ) : ℝ :=
  u⁻¹ * (Real.exp (-u) - min 1 (background u))

private def logMajorant (d : ℕ) (u : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) u +
    Real.exp (-u) + weightedPositiveReference d 1 u
private theorem integrable_logMajorant (d : ℕ) (hd : 2 ≤ d) :
    IntegrableOn (logMajorant d) (Ioi 0) := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc (0 : ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  exact (((hi.integrable_indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self).add
    (integrableOn_exp_neg_Ioi 0)).add
      (weightedPositiveReference_integrable d 1 zero_lt_one (by exact_mod_cast (by omega : 1 < d)))
private theorem logReference_bound (d : ℕ) (g : ℝ → ℝ) {u : ℝ} (hu : 0 < u)
    (hg₀ : 0 ≤ g u) (hg₁ : g u ≤ B d u) (hsmall : u ≤ 1 → 1 ≤ g u) :
    ‖logReference g u‖ ≤ logMajorant d u := by
  have hB : 0 ≤ B d u := hg₀.trans hg₁
  have hpos : 0 ≤ weightedPositiveReference d 1 u :=
    mul_nonneg (Real.rpow_nonneg hu.le _) (le_min zero_le_one hB)
  have hexp := Real.exp_pos (-u)
  rw [logReference, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu), logMajorant]
  by_cases h : u ≤ 1
  · rw [Set.indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨hu, h⟩),
      min_eq_left (hsmall h), abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    have he : -(Real.exp (-u) - 1) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hb := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hu.le)
    rw [inv_mul_cancel₀ hu.ne'] at hb
    linarith only [hb, hexp, hpos]
  · have hlarge : 1 ≤ u := le_of_lt (lt_of_not_ge h)
    rw [Set.indicator_of_notMem (show u ∉ Ioc (0 : ℝ) 1 from fun hx => h hx.2), zero_add]
    have hpow : u⁻¹ ≤ u ^ ((1 : ℝ) / 2 - 1) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hlarge (by norm_num)
    have hfrac := (inv_le_one₀ hu).mpr hlarge
    have hmin := le_min zero_le_one hg₀
    have he := mul_le_mul_of_nonneg_right hfrac hexp.le
    rw [one_mul] at he
    have hm : u⁻¹ * min 1 (g u) ≤ weightedPositiveReference d 1 u :=
      mul_le_mul hpow (min_le_min_left 1 hg₁) hmin (Real.rpow_nonneg hu.le _)
    have habs : |Real.exp (-u) - min 1 (g u)| ≤ Real.exp (-u) + min 1 (g u) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ u⁻¹ * (Real.exp (-u) + min 1 (g u)) :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hu.le)
      _ ≤ _ := by rw [mul_add]; exact add_le_add he hm
private theorem measurable_logReference (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable (logReference g) :=
  measurable_id.inv.mul ((Real.measurable_exp.comp measurable_id.neg).sub (measurable_const.min hg))

private theorem eventually_spherical_cutoff (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ sphericalGaussianBackground d N 1 := by
  have hp : 1 < B d 1 := by
    unfold B
    rw [div_one]
    exact Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  exact ((tendsto_sphericalGaussianBackground d hd 1 zero_lt_one).eventually
    (lt_mem_nhds hp)).mono fun _ h => h.le

/-- Absolute integrability of the Euclidean logarithmic reference. -/
theorem integrable_logReference_B (d : ℕ) (hd : 2 ≤ d) :
    IntegrableOn (logReference (B d)) (Ioi 0) := by
  apply (integrable_logMajorant d hd).mono'
    (measurable_logReference _ (by unfold B; fun_prop)).aestronglyMeasurable
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
    logReference_bound d _ hu (Real.rpow_nonneg (div_nonneg Real.pi_pos.le hu.le) _) le_rfl
      (fun h => one_le_B_of_le_pi d u hu (h.trans (by linarith [Real.two_le_pi])))

/-- All sufficiently large finite-sphere reference functions are absolutely integrable. -/
theorem eventually_integrable_logReference (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ N : ℕ in atTop,
      IntegrableOn (logReference (sphericalGaussianBackground d N)) (Ioi 0) := by
  filter_upwards [eventually_spherical_cutoff d hd, eventually_gt_atTop (0 : ℕ)] with N hcut hN
  apply (integrable_logMajorant d hd).mono'
    (measurable_logReference _ (measurable_sphericalGaussianBackground d N hd)).aestronglyMeasurable
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
    logReference_bound d _ hu (sphericalGaussianBackground_nonneg d N u)
      (sphericalGaussianBackground_le d N hd hN u hu)
      (fun h => hcut.trans (sphericalGaussianBackground_antitone d N hd h))

/-- The finite-sphere logarithmic reference converges to the Euclidean reference. -/
theorem tendsto_integral_logReference (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => ∫ u in Ioi (0 : ℝ), logReference (sphericalGaussianBackground d N) u)
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), logReference (B d) u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (logMajorant d)
  · exact Eventually.of_forall fun N => (measurable_logReference _
      (measurable_sphericalGaussianBackground d N hd)).aestronglyMeasurable
  · filter_upwards [eventually_spherical_cutoff d hd, eventually_gt_atTop (0 : ℕ)] with N hcut hN
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      logReference_bound d _ hu (sphericalGaussianBackground_nonneg d N u)
        (sphericalGaussianBackground_le d N hd hN u hu)
        (fun h => hcut.trans (sphericalGaussianBackground_antitone d N hd h))
  · exact integrable_logMajorant d hd
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      (tendsto_const_nhds.sub (tendsto_const_nhds.min
        (tendsto_sphericalGaussianBackground d hd u hu))).const_mul u⁻¹

end SphericalRiesz
