import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform logarithmic potential of a bounded probability density in dimension at least two. -/
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace SphericalRiesz.Localization

variable {E : Type*} [NormedAddCommGroup E]

/-- A locally integrable upper bound for the singular part of the logarithm. -/
def inverseBall (x : E) : ℝ :=
  (ball (0 : E) 1).indicator (fun y => ‖y‖⁻¹) x

theorem inverseBall_nonneg (x : E) : 0 ≤ inverseBall x := by
  exact Set.indicator_nonneg (fun y _ => inv_nonneg.mpr (norm_nonneg y)) x

theorem log_posPart_bound (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (z : E) :
    max (-Real.log ‖z‖) 0 ≤ Real.log (1 / p) + p * inverseBall z := by
  have hlog : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div₀ hp).2 hp1)
  refine max_le ?_ (add_nonneg hlog (mul_nonneg hp.le (inverseBall_nonneg z)))
  by_cases hz : z = 0
  · simpa [hz, inverseBall] using hlog
  by_cases hsmall : z ∈ ball (0 : E) 1
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h := Real.log_le_sub_one_of_pos (div_pos hp hn)
    rw [Real.log_div hp.ne' hn.ne'] at h
    rw [inverseBall, Set.indicator_of_mem hsmall, one_div, Real.log_inv]
    linarith only [h, div_eq_mul_inv p ‖z‖]
  · have hbig : 1 ≤ ‖z‖ := by simpa only [mem_ball_zero_iff, not_lt] using hsmall
    rw [inverseBall, Set.indicator_of_notMem hsmall, mul_zero, add_zero]
    exact (neg_nonpos.mpr (Real.log_nonneg hbig)).trans hlog

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable_inverseBall (hd : 2 ≤ Module.finrank ℝ E) :
    Integrable (inverseBall (E := E)) μ := by
  apply IntegrableOn.integrable_indicator _ measurableSet_ball
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := (1 : ℝ)) (by omega)
    (by exact_mod_cast (show 1 < Module.finrank ℝ E by omega))
  · filter_upwards with x
    simp only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      Real.rpow_neg_one, one_mul]
    exact le_rfl
  · exact measurable_norm.inv.aestronglyMeasurable

/-- A unit-mass density bounded by `1/p` incurs a logarithmic interaction cost
of at most `log (1/p)` plus a dimension-dependent constant, uniformly in the center. -/
theorem bounded_density_log_potential (hd : 2 ≤ Module.finrank ℝ E) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {g : E → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ᵐ y ∂μ, 0 ≤ g y) (hgp : ∀ᵐ y ∂μ, g y ≤ 1 / p)
    (hg1 : (∫ y, g y ∂μ) = 1) (x : E) :
    Integrable (fun y => g y * max (-Real.log ‖y - x‖) 0) μ ∧
      (∫ y, g y * max (-Real.log ‖y - x‖) 0 ∂μ) ≤
        Real.log (1 / p) + ∫ y : E, inverseBall y ∂μ := by
  have hinv := integrable_inverseBall (μ := μ) hd
  have hi := (hg.mul_const (Real.log (1 / p))).add (hinv.comp_sub_right x)
  have hmajor : ∀ᵐ y ∂μ, g y * max (-Real.log ‖y - x‖) 0 ≤
      g y * Real.log (1 / p) + inverseBall (y - x) := by
    filter_upwards [hg0, hgp] with y hy hb
    have hgp' : g y * p ≤ 1 := (le_div_iff₀ hp).mp hb
    calc
      _ ≤ g y * (Real.log (1 / p) + p * inverseBall (y - x)) :=
        mul_le_mul_of_nonneg_left (log_posPart_bound p hp hp1 _) hy
      _ = g y * Real.log (1 / p) + (g y * p) * inverseBall (y - x) := by ring
      _ ≤ _ := by
        apply add_le_add le_rfl
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hgp' (inverseBall_nonneg (y - x))
  have hf : Integrable (fun y => g y * max (-Real.log ‖y - x‖) 0) μ := by
    apply hi.mono' (hg.aestronglyMeasurable.mul
      (((Real.measurable_log.comp (measurable_id.sub measurable_const).norm).neg.max
        measurable_const).aestronglyMeasurable)) 
    filter_upwards [hg0, hmajor] with y hy h
    change ‖g y * max (-Real.log ‖y - x‖) 0‖ ≤ g y * Real.log (1 / p) + inverseBall (y - x)
    rwa [Real.norm_of_nonneg (mul_nonneg hy (le_max_right _ _))]
  refine ⟨hf, (integral_mono_ae hf hi hmajor).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hg.mul_const _) (hinv.comp_sub_right x), integral_mul_const,
    hg1, one_mul, integral_sub_right_eq_self]


/-- The positive part of the interaction of two independent samples is integrable,
with the same estimate as for a prescribed center. -/
theorem bounded_density_log_pair [SFinite μ] (hd : 2 ≤ Module.finrank ℝ E) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {g : E → ℝ} (hgm : Measurable g)
    (hg : Integrable g μ) (hg0 : ∀ y, 0 ≤ g y) (hgp : ∀ᵐ y ∂μ, g y ≤ 1 / p)
    (hg1 : (∫ y, g y ∂μ) = 1) :
    let F := fun z : E × E => g z.1 * (g z.2 * max (-Real.log ‖z.2 - z.1‖) 0)
    Integrable F (μ.prod μ) ∧
      (∫ z, F z ∂(μ.prod μ)) ≤ Real.log (1 / p) + ∫ y : E, inverseBall y ∂μ := by
  intro F
  let C := Real.log (1 / p) + ∫ y : E, inverseBall y ∂μ
  have hF : Measurable F :=
    (hgm.comp measurable_fst).mul ((hgm.comp measurable_snd).mul
      (((Real.measurable_log.comp (measurable_snd.sub measurable_fst).norm).neg).max measurable_const))
  have hF0 (z : E × E) : 0 ≤ F z :=
    mul_nonneg (hg0 _) (mul_nonneg (hg0 _) (le_max_right _ _))
  have hsingle (x : E) := bounded_density_log_potential hd hp hp1 hg
    (ae_of_all μ hg0) hgp hg1 x
  have hsum (x : E) : (∫ y, F (x,y) ∂μ) ≤ g x * C := by
    change (∫ y, g x * (g y * max (-Real.log ‖y - x‖) 0) ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hsingle x).2 (hg0 x)
  have hij : Integrable (fun x => ∫ y, F (x,y) ∂μ) μ := by
    apply (hg.mul_const C).mono' hF.aestronglyMeasurable.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hF0 (x,y))]
    exact hsum x
  have hFi : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all μ (fun x => (hsingle x).1.const_mul (g x)), ?_⟩
    simpa only [Real.norm_of_nonneg (hF0 _)] using hij
  refine ⟨hFi, ?_⟩
  rw [integral_prod _ hFi]
  exact (integral_mono hij (hg.mul_const C) hsum).trans_eq
    (by rw [integral_mul_const, hg1, one_mul])

end SphericalRiesz.Localization
