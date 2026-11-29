import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SphericalRiesz.LogFourierTest

/-- Bounded, varying multipliers can test an L¹-convergent sequence of densities. -/
theorem tendsto_integral_mul_of_l1 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f w : ℕ → α → ℝ) (g v : α → ℝ) (K : ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hL : Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (w n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |w n x| ≤ K)
    (hw : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ x, w n x * f n x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
  have hbound (n) : ∀ᵐ x ∂μ, ‖w n x‖ ≤ K := hb n
  have hconst : Tendsto (fun n => ∫ x, w n x * g x ∂μ) atTop (𝓝 (∫ x, v x * g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => K * |g x|)
      (fun n => (hm n).mul hg.aestronglyMeasurable) (hg.abs.const_mul K)
    · intro n
      filter_upwards [hb n] with x hx
      simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul] using mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))
    · exact hw.mono fun x hx => hx.mul_const (g x)
  have hdiff (n) : Integrable (fun x => w n x * (f n x - g x)) μ :=
    ((hf n).sub hg).bdd_mul (hm n) (hbound n)
  have hsmall : Tendsto (fun n => ∫ x, w n x * (f n x - g x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => K * (∫ x, |f n x - g x| ∂μ)) ?_
      (by simpa only [mul_zero] using hL.const_mul K)
    intro n
    rw [Real.norm_eq_abs, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hdiff n).abs
      (((hf n).sub hg).abs.const_mul K) ?_)
    filter_upwards [hb n] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hsum := hsmall.add hconst
  rw [zero_add] at hsum
  apply hsum.congr
  intro n
  rw [← integral_add (hdiff n) (hg.bdd_mul (hm n) (hbound n))]
  apply integral_congr_ae
  exact .of_forall fun x => by ring


end SphericalRiesz.LogFourierTest
