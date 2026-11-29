import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Logarithmic energy under the almost isometric charts of the sphere. -/
noncomputable section
open MeasureTheory Set
namespace SphericalRiesz.LogTransport

/-- Lean's value of the logarithm at zero gives the omitted diagonal value zero. -/
def kernel {X : Type*} [PseudoMetricSpace X] (p : X × X) : ℝ :=
  -Real.log (dist p.1 p.2)

theorem kernel_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    kernel (x, x) = 0 := by simp [kernel]

/-- The logarithmic kernel changes by at most twice the multiplicative distortion.
The zero-radius case includes every diagonal pair. -/
theorem log_radius_error {δ r ρ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hr : 0 ≤ r) (hlo : (1 - δ) * r ≤ ρ) (hhi : ρ ≤ (1 + δ) * r) :
    |(-Real.log ρ) - (-Real.log r)| ≤ 2 * δ := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    simp only [mul_zero] at hlo hhi
    simp [le_antisymm hhi hlo, hδ]
  have hm : 0 < 1 - δ := by linarith
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hm hr) hlo
  have ht : 0 < ρ / r := div_pos hρ hr
  have hl : 1 - δ ≤ ρ / r := (le_div_iff₀ hr).2 hlo
  have hu : ρ / r ≤ 1 + δ := (div_le_iff₀ hr).2 hhi
  have hi : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ hm]
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ')]
  have hlog := (Real.one_sub_inv_le_log_of_pos hm).trans (Real.log_le_log hm hl)
  have hlog' := Real.log_le_sub_one_of_pos ht
  rw [Real.log_div hρ.ne' hr.ne'] at hlog hlog'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem measurable_kernel : Measurable (kernel : X × X → ℝ) :=
  (Real.measurable_log.comp continuous_dist.measurable).neg

omit [BorelSpace X] in
/-- Log-integrability persists under transport. The integral error is bounded by
the chart distortion times twice the product of the two masses. -/
theorem pair_transport (T : X → Y) (hT : Measurable T) (S : Set X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hchart : ∀ x ∈ S, ∀ y ∈ S,
      (1 - δ) * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ (1 + δ) * dist x y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0) (hlog : Integrable kernel (μ.prod ν)) :
    Integrable kernel ((μ.map T).prod (ν.map T)) ∧
      |(∫ p, kernel p ∂(μ.map T).prod (ν.map T)) - ∫ p, kernel p ∂μ.prod ν| ≤
        2 * δ * (μ.prod ν).real univ := by
  let f : X × X → ℝ := kernel ∘ Prod.map T T
  have hf : Measurable f := measurable_kernel.comp (hT.prodMap hT)
  have he : ∀ᵐ p ∂μ.prod ν, ‖f p - kernel p‖ ≤ 2 * δ := by
    filter_upwards [show ∀ᵐ p : X × X ∂μ.prod ν, p ∈ S ×ˢ S from
      mem_ae_iff.mpr (Measure.measure_prod_compl_eq_zero hμ hν)] with p hp
    rw [Real.norm_eq_abs]
    exact log_radius_error hδ hδ' dist_nonneg (hchart _ hp.1 _ hp.2).1 (hchart _ hp.1 _ hp.2).2
  have hfi : Integrable f (μ.prod ν) := by
    apply integrable_of_norm_sub_le hf.aestronglyMeasurable hlog (integrable_const (2 * δ))
    simpa only [norm_sub_rev] using he
  rw [Measure.map_prod_map μ ν hT hT]
  refine ⟨(integrable_map_measure measurable_kernel.aestronglyMeasurable
    (hT.prodMap hT).aemeasurable).mpr hfi, ?_⟩
  rw [integral_map (hT.prodMap hT).aemeasurable measurable_kernel.aestronglyMeasurable]
  have herr := norm_integral_le_of_norm_le_const he
  rw [integral_sub hfi hlog, Real.norm_eq_abs] at herr
  exact herr


/-- Logarithmic discrepancy of two finite measures, expanded on positive measures.
The point self-interactions vanish because `kernel (x,x) = 0`. -/
def centered {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  (∫ p, kernel p ∂μ.prod μ) - 2 * (∫ p, kernel p ∂μ.prod ν) + ∫ p, kernel p ∂ν.prod ν

omit [BorelSpace X] in
/-- The centered logarithmic chart estimate for an area-preserving patch. Each source
measure has mass `n`, with no density bound required for the atomic measure. -/
theorem centered_transport (T : X → Y) (hT : Measurable T) (S : Set X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hchart : ∀ x ∈ S, ∀ y ∈ S,
      (1 - δ) * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ (1 + δ) * dist x y)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Sᶜ = 0) (hν : ν Sᶜ = 0) (n : ℕ)
    (hm : μ univ = n) (hn : ν univ = n)
    (hμμ : Integrable kernel (μ.prod μ)) (hμν : Integrable kernel (μ.prod ν))
    (hνν : Integrable kernel (ν.prod ν)) :
    |centered (μ.map T) (ν.map T) - centered μ ν| ≤ 8 * δ * (n : ℝ) ^ 2 := by
  have hmass (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
      (ha : a univ = n) (hb : b univ = n) : (a.prod b).real univ = (n : ℝ) ^ 2 := by
    rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, ha, hb]
    simp [pow_two]
  have h1 := (pair_transport T hT S δ hδ hδ' hchart μ μ hμ hμ hμμ).2
  have h2 := (pair_transport T hT S δ hδ hδ' hchart μ ν hμ hν hμν).2
  have h3 := (pair_transport T hT S δ hδ hδ' hchart ν ν hν hν hνν).2
  rw [hmass μ μ hm hm, abs_le] at h1
  rw [hmass μ ν hm hn, abs_le] at h2
  rw [hmass ν ν hn hn, abs_le] at h3
  unfold centered
  exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, h3.1],
    by linarith only [h1.2, h2.1, h3.2]⟩

end SphericalRiesz.LogTransport
