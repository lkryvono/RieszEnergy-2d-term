import Riesz.Logarithmic.SpherePair
import Riesz.Logarithmic.SphericalResidualLaw
import Riesz.Negative.SphericalAssembly

noncomputable section

open MeasureTheory RieszShowcase Riesz.Configuration Riesz.Geometry
open scoped ENNReal Classical

namespace Riesz.Negative

/-- Ordered distinct-label pair measure of a random tuple. -/
def tupleOrderedPairMean (d n : ℕ) (Q : Measure (Fin n → Rd d)) : Measure (Rd d × Rd d) :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, Q.map (fun x => (x i,x j))

theorem lintegral_tupleOrderedPairMean (d n : ℕ) (Q : Measure (Fin n → Rd d))
    (g : Rd d × Rd d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂tupleOrderedPairMean d n Q) =
      ∫⁻ x, ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i,x j) ∂Q := by
  have h (i j : Fin n) : Measurable (fun x : Fin n → Rd d => g (x i,x j)) :=
    hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  simp only [tupleOrderedPairMean, lintegral_finsetSum_measure]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => h i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_finsetSum _ (fun j _ => h i j)]
  exact Finset.sum_congr rfl (fun j _ => lintegral_map hg ((measurable_pi_apply i).prodMk (measurable_pi_apply j)))

theorem tupleOrderedPairMean_le_of_lintegral_le (d n : ℕ) (Q : Measure (Fin n → Rd d))
    (β : Measure (Rd d × Rd d))
    (h : ∀ g : Rd d × Rd d → ℝ≥0∞, Measurable g →
      (∫⁻ x, ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i,x j) ∂Q) ≤ ∫⁻ z, g z ∂β) :
    tupleOrderedPairMean d n Q ≤ β := by
  apply Measure.le_iff.mpr
  intro s hs
  have ht := h (s.indicator 1) (measurable_const.indicator hs)
  rw [← lintegral_tupleOrderedPairMean d n Q (s.indicator 1) (measurable_const.indicator hs),
    lintegral_indicator_one hs, lintegral_indicator_one hs] at ht
  exact ht

theorem integral_tupleOrderedPairMean (d n : ℕ) (Q : Measure (Fin n → Rd d))
    (g : Rd d × Rd d → ℝ) (hg : Integrable g (tupleOrderedPairMean d n Q)) :
    Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i,x j)) Q ∧
    (∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, g (x i,x j) ∂Q) =
      ∫ z, g z ∂tupleOrderedPairMean d n Q := by
  have hi := integrable_finsetSum_measure.mp hg
  have hj (i j : Fin n) (hm : j ∈ Finset.univ.erase i) :=
    integrable_finsetSum_measure.mp (hi i (Finset.mem_univ i)) j hm
  have hc (i j : Fin n) (hm : j ∈ Finset.univ.erase i) :
      Integrable (fun x : Fin n → Rd d => g (x i, x j)) Q :=
    (hj i j hm).comp_measurable ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (hc i)), ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (hc i)),
    tupleOrderedPairMean, integral_finsetSum_measure hi]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (hc i), integral_finsetSum_measure (hj i)]
  exact Finset.sum_congr rfl fun j hm =>
    (integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
      (hj i j hm).aestronglyMeasurable).symm

/-- With pair repulsion, the unit-power physical energy controls the logarithmic energy. -/
theorem log_pair_deficit_le_distance (d : ℕ) (α β : Measure (Rd d × Rd d)) (h : α ≤ β)
    (hlog : Integrable (fun z : Rd d × Rd d => -Real.log ‖z.1-z.2‖) β)
    (hdist : Integrable (fun z : Rd d × Rd d => ‖z.1-z.2‖) β) :
    (∫ z, -Real.log ‖z.1-z.2‖ ∂α) - (∫ z, -Real.log ‖z.1-z.2‖ ∂β) ≤
      (∫ z, ‖z.1-z.2‖ ∂β) - (∫ z, ‖z.1-z.2‖ ∂α) := by
  have hpos (z : Rd d × Rd d) : 0 ≤ -Real.log ‖z.1-z.2‖ + ‖z.1-z.2‖ := by
    rcases (norm_nonneg (z.1-z.2)).eq_or_lt with hz | hz
    · simp [← hz]
    · linarith [Real.log_le_sub_one_of_pos hz]
  have hcomp := integral_mono_measure h (Filter.Eventually.of_forall hpos) (hlog.add hdist)
  simp only [integral_add (hlog.mono_measure h) (hdist.mono_measure h),
    integral_add hlog hdist] at hcomp
  linarith only [hcomp]


/-- For a bounded tuple law, its mean signed distance discrepancy is the distance-kernel
integral of the deficit between the product background and its ordered pair measure. -/
theorem expected_unit_power_energy_eq_deficit (d n : ℕ) (Q : Measure (Fin n → Rd d))
    [IsProbabilityMeasure Q] (ν : FiniteMeasure (Rd d))
    (hmean : tupleMeanMeasure d n Q = (ν : Measure (Rd d)))
    (S : Set (Rd d)) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hQ : ∀ᵐ x ∂Q, ∀ i, x i ∈ S)
    (hpair : tupleOrderedPairMean d n Q ≤ (ν : Measure (Rd d)).prod (ν : Measure (Rd d))) :
    (∫ x, negativeTupleSignedEnergy d n 1 ν x ∂Q) =
      (∫ z, ‖z.1-z.2‖ ∂(ν : Measure (Rd d)).prod (ν : Measure (Rd d))) -
      ∫ z, ‖z.1-z.2‖ ∂tupleOrderedPairMean d n Q := by
  obtain ⟨L, hL⟩ := Metric.isBounded_iff.mp hbounded
  have hdiam (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ‖x-y‖ ≤ L := by
    simpa only [dist_eq_norm] using hL hx hy
  have hν := tupleMeanMeasure_concentrated d n Q S hS hQ
  have hInt (μ ρ : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
      (hμ : μ Sᶜ = 0) (hρ : ρ Sᶜ = 0) :
      Integrable (fun z : Rd d × Rd d => ‖z.1-z.2‖ ^ (1 : ℝ)) (μ.prod ρ) :=
    Riesz.Analysis.integrable_rpow_distance 1 L (by norm_num) μ ρ
      (Riesz.Analysis.ae_distance_le_of_concentrated μ ρ S L hμ hρ hdiam)
  let a : Rd d × Rd d → ℝ := fun z => ‖z.1-z.2‖
  have ha : Integrable a ((tupleMeanMeasure d n Q).prod (tupleMeanMeasure d n Q)) := by
    simpa only [a, Real.rpow_one] using hInt _ _ hν hν
  have he : ∀ᵐ x ∂Q, negativeTupleSignedEnergy d n 1 ν x =
      -centeredTupleCross d n n Q Q (fun y z => ‖y-z‖) (x,x) := by
    filter_upwards [hQ] with x hx
    letI := tupleCounting_isFiniteMeasure d n x
    have hμ := (tupleCounting_compl_eq_zero_iff d n x S hS).mpr hx
    change Riesz.Analysis.signedDiscrepancyEnergy 1
      ((tupleCounting d n x).toSignedMeasure - (ν : Measure (Rd d)).toSignedMeasure) = _
    rw [← Measure.toSignedMeasure_congr hmean, negativeSignedDifference_eq_rpow_cross d 1 L (by norm_num) (by norm_num) _ _
      (congrArg ENNReal.toReal ((tupleCounting_univ d n x).trans
        (tupleMeanMeasure_univ_eq_count d n Q).symm)) S hS hμ hν hdiam,
      finiteDiscrepancyCross_eq_tuple d n n _ x x _ _ (hInt _ _ hμ hμ)
        (hInt _ _ hμ hν) (hInt _ _ hν hμ), tupleDiscrepancyCross_eq_centered]
    simp
  have hi : Integrable (fun x => ∑ ij : Fin n × Fin n, ‖x ij.1 - x ij.2‖) Q := by
    simpa only [Real.rpow_one] using tupleSelfPair_rpow_integrable d n 1 (by norm_num) Q S hbounded hQ
  have hj := tupleMeanMeasure_integrable_sum d n Q _ ha.integral_prod_left
  have hk := tupleMeanMeasure_integrable_sum d n Q _ ha.integral_prod_right
  have hself (x : Fin n → Rd d) : (∑ ij : Fin n × Fin n, ‖x ij.1-x ij.2‖) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, a (x i,x j) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_erase Finset.univ (f := fun j => ‖x i-x j‖) (a := i) (by simp)).symm
  rw [integral_congr_ae he, integral_neg]
  simp only [centeredTupleCross]
  have hab := hi.sub hj
  have habc := hab.sub hk
  have hconst : Integrable (fun _ : Fin n → Rd d => ∫ z, a z ∂(tupleMeanMeasure d n Q).prod
      (tupleMeanMeasure d n Q)) Q := integrable_const _
  have eadd := integral_add habc hconst
  have esub := integral_sub hab hk
  have esub' := integral_sub hi hj
  dsimp only [Pi.sub_apply, a] at eadd esub esub'
  rw [eadd, esub, esub', integral_const, probReal_univ, one_smul,
    tupleMeanMeasure_integral_sum d n Q _ ha.integral_prod_left,
    tupleMeanMeasure_integral_sum d n Q _ ha.integral_prod_right,
    ← integral_prod a ha, ← integral_prod_symm a ha]
  have hp := (integral_tupleOrderedPairMean d n Q a ((show Integrable a ((ν : Measure (Rd d)).prod (ν : Measure (Rd d))) by simpa only [hmean] using ha).mono_measure hpair)).2
  simp_rw [hself]
  rw [hp, hmean]
  dsimp [a]
  ring


/-- An exact-count filling of a spherical residual region, with an extensive logarithmic
budget controlled by the existing unit-power rounding construction. -/
theorem exists_log_residual_filling (d : ℕ) (hd : 2 ≤ d)
    (A : ResidualSphericalAtlas d) (r R : ℝ) (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (S : Set (Sphere d)) (hS : MeasurableSet S) (M : ℕ)
    (hM : (residualPhysicalBackground d R S : Measure (Rd (d+1))) Set.univ = M)
    :
    ∃ Q : Measure (Fin M → Rd (d+1)), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ (fun y : Sphere d => R • y.val) '' S) ∧
      tupleMeanMeasure (d+1) M Q = (residualPhysicalBackground d R S : Measure (Rd (d+1))) ∧
      (tupleOrderedPairMean (d+1) M Q ≤ (residualPhysicalBackground d R S : Measure (Rd (d+1))).prod
        (residualPhysicalBackground d R S : Measure (Rd (d+1)))) ∧
      Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -Real.log ‖x i-x j‖) Q ∧
      ((∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -Real.log ‖x i-x j‖ ∂Q) -
        ∫ z, -Real.log ‖z.1-z.2‖ ∂(residualPhysicalBackground d R S : Measure (Rd (d+1))).prod
          (residualPhysicalBackground d R S : Measure (Rd (d+1)))) ≤
        residualSphericalFillingConstant d A 1 * (r * M + R ^ d * r ^ (1 - (d : ℝ))) := by
  have hlog := SphericalRiesz.LogSpherePair.residualPhysicalBackground_log_integrable d hd R hR S
  obtain ⟨Q,hQ,hgood,hmean,hpair,_,hcost⟩ :=
    exists_residualSphericalFilling_repulsive d hd A 1 r R (by norm_num) (by norm_num) hr hrR hR S hS M hM
  letI : IsProbabilityMeasure Q := hQ
  have hp := tupleOrderedPairMean_le_of_lintegral_le (d+1) M Q _ hpair
  have hball : ∀ᵐ x ∂Q, ∀ i, x i ∈ Metric.closedBall (0 : Rd (d+1)) R := by
    filter_upwards [hgood] with x hx i
    obtain ⟨y,_,hy⟩ := hx.2 i
    rw [← hy, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      y.property, mul_one]
  have hbd := (isCompact_closedBall (0 : Rd (d+1)) R).isBounded
  have hdist := independentTuple_rpow_kernel_integrable (d+1) M M 1 (by norm_num) Q Q
    (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet hbd hball hball
  simp only [Real.rpow_one, hmean] at hdist
  let g := fun z : Rd (d+1) × Rd (d+1) => -Real.log ‖z.1-z.2‖
  obtain ⟨hI,hE⟩ := integral_tupleOrderedPairMean (d+1) M Q g (hlog.mono_measure hp)
  refine ⟨Q,hQ,hgood,hmean,hp,hI,?_⟩
  rw [hE]
  have h := (log_pair_deficit_le_distance _ _ _ hp hlog hdist).trans_eq
    (expected_unit_power_energy_eq_deficit (d+1) M Q _ hmean _ Metric.isClosed_closedBall.measurableSet
      hbd hball hp).symm
  exact h.trans (by simpa only [Real.rpow_one] using hcost)


open SphericalRiesz.LogCube (logKernel)

/-- With mean fixed, the two mixed terms subtract two copies of the background energy. -/
theorem expected_log_tuple_discrepancy (d n : ℕ) (Q : Measure (Fin n → Rd d))
    [IsProbabilityMeasure Q] (ν : Measure (Rd d)) (hmean : tupleMeanMeasure d n Q = ν)
    (hbg : Integrable (fun z : Rd d × Rd d => -Real.log ‖z.1-z.2‖) (ν.prod ν))
    (hpair : Integrable (fun x => ∑ i, ∑ j ∈ Finset.univ.erase i, -Real.log ‖x i-x j‖) Q) :
    Integrable (fun x => tupleDiscrepancyCross d n n ν ν (logKernel d) (x,x)) Q ∧
    (∫ x, tupleDiscrepancyCross d n n ν ν (logKernel d) (x,x) ∂Q) =
      (∫ x, ∑ i, ∑ j ∈ Finset.univ.erase i, -Real.log ‖x i-x j‖ ∂Q) -
        ∫ z, -Real.log ‖z.1-z.2‖ ∂ν.prod ν := by
  subst ν
  simp only [tupleDiscrepancyCross_eq_centered, centeredTupleCross]
  let a (z : Rd d × Rd d) := logKernel d z.1 z.2
  have ha : Integrable a ((tupleMeanMeasure d n Q).prod (tupleMeanMeasure d n Q)) := hbg
  have hself (x : Fin n → Rd d) : (∑ ij : Fin n × Fin n, logKernel d (x ij.1) (x ij.2)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, -Real.log ‖x i-x j‖ := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_erase Finset.univ (f := fun j => logKernel d (x i) (x j)) (a := i) (by simp)).symm
  simp_rw [hself]
  have hj := tupleMeanMeasure_integrable_sum d n Q _ ha.integral_prod_left
  have hk := tupleMeanMeasure_integrable_sum d n Q _ ha.integral_prod_right
  have hab := hpair.sub hj
  have habc := hab.sub hk
  have hconst : Integrable (fun _ : Fin n → Rd d => ∫ z, a z ∂(tupleMeanMeasure d n Q).prod
      (tupleMeanMeasure d n Q)) Q := integrable_const _
  refine ⟨habc.add hconst, ?_⟩
  have eadd := integral_add habc hconst
  have esub := integral_sub hab hk
  have esub' := integral_sub hpair hj
  dsimp only [Pi.sub_apply, a] at eadd esub esub'
  rw [eadd, esub, esub', integral_const, probReal_univ, one_smul,
    tupleMeanMeasure_integral_sum d n Q _ ha.integral_prod_left,
    tupleMeanMeasure_integral_sum d n Q _ ha.integral_prod_right,
    ← integral_prod a ha, ← integral_prod_symm a ha]
  dsimp [a,logKernel]
  ring

/-- Exact-count, exact-mean logarithmic boundary filling in the centered tuple convention. -/
theorem exists_log_residual_cross_filling (d : ℕ) (hd : 2 ≤ d)
    (A : ResidualSphericalAtlas d) (r R : ℝ) (hr : 1 ≤ r) (hrR : r ≤ R) (hR : 0 < R)
    (S : Set (Sphere d)) (hS : MeasurableSet S) (M : ℕ)
    (hM : (residualPhysicalBackground d R S : Measure (Rd (d+1))) Set.univ = M)
    :
    ∃ Q : Measure (Fin M → Rd (d+1)), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ (fun y : Sphere d => R • y.val) '' S) ∧
      tupleMeanMeasure (d+1) M Q = (residualPhysicalBackground d R S : Measure (Rd (d+1))) ∧
      (tupleOrderedPairMean (d+1) M Q ≤ (residualPhysicalBackground d R S : Measure (Rd (d+1))).prod
        (residualPhysicalBackground d R S : Measure (Rd (d+1)))) ∧
      Integrable (fun x => tupleDiscrepancyCross (d+1) M M (residualPhysicalBackground d R S)
        (residualPhysicalBackground d R S) (SphericalRiesz.LogCube.logKernel (d+1)) (x,x)) Q ∧
      (∫ x, tupleDiscrepancyCross (d+1) M M (residualPhysicalBackground d R S)
        (residualPhysicalBackground d R S) (SphericalRiesz.LogCube.logKernel (d+1)) (x,x) ∂Q) ≤
        residualSphericalFillingConstant d A 1 * (r * M + R ^ d * r ^ (1 - (d : ℝ))) := by
  obtain ⟨Q,hQ,hgood,hmean,hpair,hi,hbudget⟩ := exists_log_residual_filling d hd A r R hr hrR hR S hS M hM
  letI : IsProbabilityMeasure Q := hQ
  have ha := SphericalRiesz.LogSpherePair.residualPhysicalBackground_log_integrable d hd R hR S
  obtain ⟨hi', he⟩ := expected_log_tuple_discrepancy (d+1) M Q _ hmean ha hi
  exact ⟨Q,hQ,hgood,hmean,hpair,hi',he.trans_le hbudget⟩

end Riesz.Negative
