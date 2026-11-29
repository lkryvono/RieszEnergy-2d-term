import Riesz.Logarithmic.SignedRepresentation
import Riesz.Logarithmic.WindowMeasures

noncomputable section
open MeasureTheory Set Filter RieszShowcase Riesz.Negative Riesz.Configuration
open scoped ENNReal CompactlySupported Classical

namespace SphericalRiesz.Window

/-- The logarithmic kernel is integrable against a bounded density on a bounded set,
including when the other factor has atoms. -/
theorem boundedDensity_log_integrable (d : ℕ) (hd : 2 ≤ d)
    (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Set (Rd d)) (hK : MeasurableSet K) (hb : Bornology.IsBounded K)
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hbound : ν ≤ C • volume) :
    Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (μ.prod ν) := by
  let ρ : Measure (Rd d) := volume.restrict K
  letI : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hρ : ρ Kᶜ = 0 := by simp [ρ, Measure.restrict_apply, hK.compl]
  have hi := LogCube.logKernel_prod_integrable_of_concentrated d hd μ ρ
    Measure.restrict_le_self K hb hμ hρ
  have hdom : ν ≤ C • ρ := by
    have h := Measure.restrict_mono_measure hbound K
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν), Measure.restrict_smul] at h
  have hi' : Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (μ.prod (C • ρ)) := by
    rw [Measure.prod_smul_right]
    exact hi.smul_measure hC
  exact hi'.mono_measure (Measure.prod_mono le_rfl hdom)

theorem cutoff_null_outside (d : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasureOnCompacts μ]
    (φ : C_c(Rd d, ℝ)) (K : Set (Rd d)) (hK : MeasurableSet K) (hφ : tsupport φ ⊆ K) :
    (cutoffMeasure d μ φ : Measure (Rd d)) Kᶜ = 0 := by
  change μ.withDensity _ Kᶜ = 0
  rw [withDensity_apply _ hK.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hK.compl] with x hx
  have hx' : x ∉ tsupport φ := fun hx' => hx (hφ hx')
  simp [image_eq_zero_of_notMem_tsupport hx']

/-- All three kernel products for the actual signed window are absolutely integrable
for each simple configuration, including configurations with negative diffuse input. -/
theorem window_log_integrable (d : ℕ) (hd : 2 ≤ d) (φ ψ : C_c(Rd d, ℝ))
    (η : CountingConfiguration d) (hη : IsSimpleConfiguration d η.val) :
    let μ : Measure (Rd d) := positiveWindow d φ ψ η
    let ν : Measure (Rd d) := negativeWindow d φ ψ η
    let k := fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2
    Integrable k (μ.prod μ) ∧ Integrable k (μ.prod ν) ∧ Integrable k (ν.prod ν) := by
  dsimp only
  let K := tsupport φ ∪ tsupport ψ
  have hK : IsCompact K := φ.hasCompactSupport.union ψ.hasCompactSupport
  have hφK : tsupport φ ⊆ K := subset_union_left
  have hψK : tsupport ψ ⊆ K := subset_union_right
  let A : Measure (Rd d) := cutoffMeasure d η.val φ
  let U : Measure (Rd d) := cutoffMeasure d volume φ
  let V : Measure (Rd d) := cutoffMeasure d volume ψ
  let c := ENNReal.ofReal (-discrepancy d φ η)
  let e := ENNReal.ofReal (discrepancy d φ η)
  let B := c • V
  let C := U + e • V
  letI : IsFiniteMeasure B := V.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (e • V) := V.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure C := inferInstanceAs (IsFiniteMeasure (U + e • V))
  have hA : A Kᶜ = 0 := cutoff_null_outside _ _ _ _ hK.measurableSet hφK
  have hU : U Kᶜ = 0 := cutoff_null_outside _ _ _ _ hK.measurableSet hφK
  have hV : V Kᶜ = 0 := cutoff_null_outside _ _ _ _ hK.measurableSet hψK
  have hB : B Kᶜ = 0 := by simp [B, Measure.smul_apply, hV]
  have hC : C Kᶜ = 0 := by simp [C, hU, hV]
  let a := ENNReal.ofReal ‖φ.toBoundedContinuousFunction‖
  let b := ENNReal.ofReal ‖ψ.toBoundedContinuousFunction‖
  have hu : U ≤ a • volume := cutoff_le_smul_volume d φ _
    fun x => (Real.le_norm_self _).trans (φ.toBoundedContinuousFunction.norm_coe_le_norm x)
  have hv : V ≤ b • volume := cutoff_le_smul_volume d ψ _
    fun x => (Real.le_norm_self _).trans (ψ.toBoundedContinuousFunction.norm_coe_le_norm x)
  have hb : B ≤ (c*b) • volume := fun S => by
    simpa only [B, Measure.smul_apply, smul_eq_mul, mul_assoc] using mul_le_mul_right (hv S) c
  have hc : C ≤ (a + e*b) • volume := fun S => by
    simpa only [C, Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_mul, mul_assoc] using
      add_le_add (hu S) (mul_le_mul_right (hv S) e)
  let k := fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2
  have withB (ρ : Measure (Rd d)) [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0) : Integrable k (ρ.prod B) :=
    boundedDensity_log_integrable d hd ρ B K hK.measurableSet hK.isBounded hρ hB _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hb
  have withC (ρ : Measure (Rd d)) [IsFiniteMeasure ρ] (hρ : ρ Kᶜ = 0) : Integrable k (ρ.prod C) :=
    boundedDensity_log_integrable d hd ρ C K hK.measurableSet hK.isBounded hρ hC _
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hc
  obtain ⟨n,x,_,hx,_⟩ := simple_bounded_restrict_representation d η.val hη K hK.measurableSet hK.isBounded
  have hAA : Integrable k (A.prod A) := by
    dsimp only [A]
    rw [atom_measure_eq d n η φ K hK.measurableSet hφK x hx]
    exact integrable_weightedAtomic_prod d n x _ _ k
  change Integrable k ((A+B).prod (A+B)) ∧ Integrable k ((A+B).prod C) ∧ Integrable k (C.prod C)
  refine ⟨Neutral.integrable_symmetric_sum_product (LogCube.logKernel d)
    (fun x y => by simp only [LogCube.logKernel, norm_sub_rev x y]) A B hAA (withB A hA) (withB B hB),
    ?_, withC C hC⟩
  rw [Measure.add_prod]
  exact (withC A hA).add_measure (withC B hB)

end SphericalRiesz.Window
