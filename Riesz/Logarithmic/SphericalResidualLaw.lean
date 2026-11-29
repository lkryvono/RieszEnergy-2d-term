import Riesz.Logarithmic.Rounding
import Riesz.Configuration.PositiveFiniteCellLaws

noncomputable section

open MeasureTheory RieszShowcase Riesz.Configuration Riesz.Geometry ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace Riesz.Negative

/-- Preserve the counting-measure pushforward while transporting the existing signed-energy bound. -/
theorem exists_tuple_law_recording_map
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d M : ℕ) (q L : ℝ) (hq : 0 < q) (hq2 : q < 2)
    (F : Ω → Measure (Rd d)) [∀ p, IsFiniteMeasure (F p)] (hF : Measurable F)
    (ν : FiniteMeasure (Rd d)) (hνmass : (ν : Measure (Rd d)) Set.univ = M)
    (S : Set (Rd d)) (hS : MeasurableSet S) (hν : (ν : Measure (Rd d)) Sᶜ = 0)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ L)
    (hgood : ∀ᵐ p ∂P, (IsSimpleConfiguration d (F p) ∧ F p Set.univ = (M : ℝ≥0∞)) ∧
      F p Sᶜ = 0)
    (hmean : ∀ D : Set (Rd d), MeasurableSet D → (∫⁻ p, F p D ∂P) = ν D) :
    ∃ Q : Measure (Fin M → Rd d), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ S) ∧
      Q.map (tupleCounting d M) = P.map F ∧
      tupleMeanMeasure d M Q = (ν : Measure (Rd d)) ∧
      Integrable (negativeTupleSignedEnergy d M q ν) Q ∧
      (∫ x, negativeTupleSignedEnergy d M q ν x ∂Q) =
        ∫ p, Riesz.Analysis.signedDiscrepancyEnergy q
          ((F p).toSignedMeasure - (ν : Measure (Rd d)).toSignedMeasure) ∂P := by
  let Γ := P.map F
  letI : IsProbabilityMeasure Γ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hΓ : ∀ᵐ μ ∂Γ, IsSimpleConfiguration d μ ∧ μ Set.univ = (M : ℝ≥0∞) :=
    (ae_map_iff hF.aemeasurable (measurableSet_simple_fixed_count d M)).mpr
      (hgood.mono (fun p hp => hp.1))
  obtain ⟨Q, hQ, hinj, hmap⟩ := exists_tuple_law_of_simple_fixed_count d M Γ hΓ
  letI : IsProbabilityMeasure Q := hQ
  letI : ∀ x : Fin M → Rd d, IsFiniteMeasure (tupleCounting d M x) :=
    fun x => tupleCounting_isFiniteMeasure d M x
  have hΓsupport : ∀ᵐ μ ∂Γ, μ Sᶜ = 0 :=
    (ae_map_iff hF.aemeasurable
      (measurableSet_eq_fun (Measure.measurable_coe hS.compl) measurable_const)).mpr
      (hgood.mono (fun p hp => hp.2))
  have hsupport : ∀ᵐ x ∂Q, tupleCounting d M x Sᶜ = 0 := by
    rw [← hmap] at hΓsupport
    exact (ae_map_iff (measurable_tupleCounting d M).aemeasurable
      (measurableSet_eq_fun (Measure.measurable_coe hS.compl) measurable_const)).mp hΓsupport
  have hQgood : ∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ S := by
    filter_upwards [hinj, hsupport] with x hx hs
    exact ⟨hx, (tupleCounting_compl_eq_zero_iff d M x S hS).mp hs⟩
  have hQmean : tupleMeanMeasure d M Q = (ν : Measure (Rd d)) := by
    apply Measure.ext
    intro D hD
    rw [tupleMeanMeasure_apply d M Q D hD]
    calc
      (∫⁻ x, tupleCounting d M x D ∂Q) =
          ∫⁻ μ, μ D ∂Q.map (tupleCounting d M) :=
        (lintegral_map (Measure.measurable_coe hD) (measurable_tupleCounting d M)).symm
      _ = ∫⁻ μ, μ D ∂P.map F := by rw [hmap]
      _ = ∫⁻ p, F p D ∂P := lintegral_map (Measure.measurable_coe hD) hF
      _ = (ν : Measure (Rd d)) D := (hmean D hD).trans
        (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure ν D)
  have hQi : Integrable (negativeTupleSignedEnergy d M q ν) Q := by
    exact finiteDifferenceDiscrepancy_integrable Q d M q L hq hq2
      (tupleCounting d M) (measurable_tupleCounting d M) (ν : Measure (Rd d)) hνmass
      S hS hν hdiam (hsupport.mono (fun x hx => ⟨hx, tupleCounting_univ d M x⟩))
  let G : Measure (Rd d) → ℝ := fun μ =>
    Riesz.Analysis.differenceKernelQuadratic (fun x y : Rd d => K_s (-q) ‖x - y‖)
      (boundedMeasureKernel d M μ) (ν : Measure (Rd d))
  have hG : StronglyMeasurable G := by
    apply stronglyMeasurable_boundedQuadratic
    simpa only [K_s, neg_neg, Pi.sub_apply] using
      (((measurable_fst.sub measurable_snd).norm.pow_const q).div_const (-q)).stronglyMeasurable
  have hGE (μ : Measure (Rd d)) [IsFiniteMeasure μ]
      (hm : μ Set.univ = (M : ℝ≥0∞)) (hs : μ Sᶜ = 0) :
      G μ = Riesz.Analysis.signedDiscrepancyEnergy q
        (μ.toSignedMeasure - (ν : Measure (Rd d)).toSignedMeasure) := by
    dsimp only [G]
    simp only [boundedMeasureKernel, Kernel.coe_mk, if_pos hm.le]
    exact (Riesz.Analysis.signedDiscrepancyEnergy_sub_toSignedMeasure q L hq hq2
      μ (ν : Measure (Rd d)) (congrArg ENNReal.toReal (hm.trans hνmass.symm))
      S hS hs hν hdiam).symm
  have heQ : ∀ᵐ x ∂Q, G (tupleCounting d M x) = negativeTupleSignedEnergy d M q ν x :=
    hsupport.mono (fun x hx => hGE _ (tupleCounting_univ d M x) hx)
  have heP : ∀ᵐ p ∂P, G (F p) = Riesz.Analysis.signedDiscrepancyEnergy q
      ((F p).toSignedMeasure - (ν : Measure (Rd d)).toSignedMeasure) :=
    hgood.mono (fun p hp => hGE _ hp.1.2 hp.2)
  refine ⟨Q, hQ, hQgood, hmap, hQmean, hQi, ?_⟩
  calc
    _ = ∫ x, G (tupleCounting d M x) ∂Q := integral_congr_ae (Filter.EventuallyEq.symm heQ)
    _ = ∫ μ, G μ ∂Γ := by
      rw [← hmap]
      exact (integral_map_of_stronglyMeasurable (measurable_tupleCounting d M) hG).symm
    _ = ∫ p, G (F p) ∂P := integral_map_of_stronglyMeasurable hF hG
    _ = _ := integral_congr_ae heP


/-- The fixed-count residual sphere law simultaneously has the power budget and domination
of its ordered factorial pair measure by the product of its two means. -/
theorem exists_residualSphericalFilling_repulsive (d : ℕ) (hd : 2 ≤ d)
    (A : ResidualSphericalAtlas d) (q r R : ℝ) (hq : 0 < q) (hq2 : q < 2)
    (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (S : Set (Sphere d)) (hS : MeasurableSet S) (M : ℕ)
    (hM : (residualPhysicalBackground d R S : Measure (Rd (d + 1))) Set.univ = M) :
    ∃ Q : Measure (Fin M → Rd (d + 1)), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧
        ∀ i, x i ∈ (fun y : Sphere d => R • y.val) '' S) ∧
      tupleMeanMeasure (d + 1) M Q = (residualPhysicalBackground d R S : Measure (Rd (d + 1))) ∧
      (∀ g : Rd (d+1) × Rd (d+1) → ℝ≥0∞, Measurable g →
        (∫⁻ x, ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i,x j) ∂Q) ≤
          ∫⁻ z, g z ∂((residualPhysicalBackground d R S : Measure (Rd (d+1))).prod
            (residualPhysicalBackground d R S : Measure (Rd (d+1))))) ∧
      Integrable (negativeTupleSignedEnergy (d + 1) M q (residualPhysicalBackground d R S)) Q ∧
      (∫ x, negativeTupleSignedEnergy (d + 1) M q (residualPhysicalBackground d R S) x ∂Q) ≤
        residualSphericalFillingConstant d A q * (r ^ q * M + R ^ d * r ^ (q - (d : ℝ))) := by
  obtain ⟨k, hk⟩ := exists_residualSphericalFilling_marks d hd A q r R hq hq2 hr hrR hR S hS M hM
  let n := residualFineCount d A R hR S
  let ν := residualFineMeasures d A R hR S
  let labels := residualCoarseLabels d A R hR S k r
  let masks := fun u => partitionRoundingMasks (labels u)
  let hmasks := (measurable_partitionRoundingMasks (n := n)).comp
    (measurable_residualCoarseLabels d A R hR S k r)
  let P := residualSamplingRoundingMarks (d + 1) n k ν masks hmasks
  let F := residualSampledMeasure (d + 1) n ν
  change IsProbabilityMeasure P ∧ Measurable F ∧ _ at hk
  rcases hk with ⟨hP, hF, hgood, hmean, hi, hb⟩
  letI : IsProbabilityMeasure P := hP
  let T := (fun y : Sphere d => R • y.val) '' S
  have hT : MeasurableSet T := by
    exact (((Homeomorph.smulOfNeZero R hR.ne' : Rd (d + 1) ≃ₜ Rd (d + 1)).isClosedEmbedding.comp
      (isClosed_eq continuous_norm continuous_const :
        IsClosed {x : Rd (d + 1) | ‖x‖ = (1 : ℝ)}).isClosedEmbedding_subtypeVal).measurableEmbedding.measurableSet_image).mpr hS
  have hνT : (residualPhysicalBackground d R S : Measure (Rd (d + 1))) Tᶜ = 0 := by
    rw [← hmean Tᶜ hT.compl]
    simpa only [lintegral_zero] using lintegral_congr_ae (hgood.mono (fun p hp => hp.2))
  have hdiam (x : Rd (d + 1)) (hx : x ∈ T) (y : Rd (d + 1)) (hy : y ∈ T) :
      ‖x - y‖ ≤ 2 * R := by
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact (norm_sub_le _ _).trans (by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR, a.property, b.property, mul_one]
      linarith)
  obtain ⟨Q, hQ, hQgood, hmap, hQmean, hQi, heq⟩ :=
    exists_tuple_law_recording_map P (d + 1) M q (2 * R) hq hq2 F hF
      (residualPhysicalBackground d R S) hM T hT hνT hdiam hgood
      (fun D hD => (hmean D hD).trans
        (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure (residualPhysicalBackground d R S) D).symm)
  refine ⟨Q, hQ, hQgood, hQmean, ?_, hQi, heq.trans_le hb⟩
  intro g hg
  let g₀ (z : Rd (d+1) × Rd (d+1)) := if z.1 = z.2 then 0 else g z
  have hg₀ : Measurable g₀ := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const hg
  have hdiag (x : Rd (d+1)) : g₀ (x,x) = 0 := if_pos rfl
  have hΓ : ∀ᵐ μ ∂P.map F, IsSimpleConfiguration (d+1) μ :=
    (ae_map_iff hF.aemeasurable (measurableSet_isSimpleConfiguration (d+1))).mpr
      (hgood.mono fun _ hp => hp.1.1)
  have hwin := aemeasurable_windowPairIntegral_of_simple (d+1) (P.map F) hΓ g hg
  calc
    _ = ∫⁻ x, windowPairIntegral (d+1) g (tupleCounting (d+1) M x) ∂Q :=
      lintegral_congr_ae (hQgood.mono fun x hx =>
        (tupleCounting_offSite_lintegral (d+1) M x hx.1 g).symm)
    _ = ∫⁻ μ, windowPairIntegral (d+1) g μ ∂P.map F := by
      rw [← hmap]
      exact (lintegral_map' (hmap.symm ▸ hwin) (measurable_tupleCounting _ _).aemeasurable).symm
    _ = ∫⁻ p, windowPairIntegral (d+1) g (F p) ∂P := lintegral_map' hwin hF.aemeasurable
    _ = ∫⁻ p, ∫⁻ z, g₀ z ∂(F p).prod (F p) ∂P := by
      exact lintegral_congr (fun p => (lintegral_prod g₀ hg₀.aemeasurable).symm)
    _ ≤ ∫⁻ z, g₀ z ∂((cellMeasureSum (d+1) n ν).prod (cellMeasureSum (d+1) n ν)) :=
      residualSamplingRoundingMarks_offsite_le (d+1) n k ν
        (residualFineMeasures_sampling_inputs d hd A R hR S hS).2.1 masks hmasks g₀ hg₀ hdiag
    _ ≤ _ := by
      change (∫⁻ z, g₀ z ∂((cellMeasureSum _ _ (residualFineMeasures d A R hR S)).prod _)) ≤ _
      rw [show cellMeasureSum _ _ (residualFineMeasures d A R hR S) =
        (residualPhysicalBackground d R S : Measure _) from residualFineMeasures_sum d A R hR S hS]
      exact lintegral_mono (fun z => by simp [g₀]; split <;> simp)




end Riesz.Negative
