import Riesz.Logarithmic.Filling
import Riesz.Logarithmic.Rounding
import Riesz.Logarithmic.Cube
import Riesz.Negative.ReverseCubeComparison

/-! # Pair bounds for logarithmic rounding with fixed weighted sites and diffuse cells -/
noncomputable section
open MeasureTheory ProbabilityTheory RieszShowcase Riesz.Negative
open scoped ENNReal Classical

namespace SphericalRiesz.LogCube

def siteMarginal (d a n : ℕ) (x : Fin a → Rd d) (ν : Fin n → FiniteMeasure (Rd d)) :
    Fin (a+n) → Measure (Rd d) :=
  Fin.append (fun i => Measure.dirac (x i)) (fun i => ((ν i).normalize : Measure (Rd d)))

theorem sampledAtomicSites_pair_preserving (d a n : ℕ) (x : Fin a → Rd d)
    (ν : Fin n → FiniteMeasure (Rd d)) (i j : Fin (a+n)) (hij : i ≠ j) :
    MeasurePreserving (fun u => (sampledAtomicSites d a n x ν u i,
      sampledAtomicSites d a n x ν u j)) (uniformCellMarks n)
      ((siteMarginal d a n x ν i).prod (siteMarginal d a n x ν j)) := by
  revert hij
  refine Fin.addCases ?_ ?_ i
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j _
      simp only [siteMarginal, sampledAtomicSites, Fin.append_left, Measure.dirac_prod_dirac]
      exact ⟨measurable_const, by simp⟩
    · intro j _
      simp only [siteMarginal, sampledAtomicSites, Fin.append_left, Fin.append_right,
        Measure.dirac_prod]
      exact (show MeasurePreserving (Prod.mk (x i)) ((ν j).normalize : Measure (Rd d)) _
        from ⟨measurable_prodMk_left,rfl⟩).comp (sampledCellSites_coordinate_measurePreserving d n ν j)
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j _
      simp only [siteMarginal, sampledAtomicSites, Fin.append_left, Fin.append_right,
        Measure.prod_dirac]
      exact (show MeasurePreserving (fun y : Rd d => (y,x j)) ((ν i).normalize : Measure (Rd d)) _
        from ⟨measurable_prodMk_right,rfl⟩).comp (sampledCellSites_coordinate_measurePreserving d n ν i)
    · intro j hij
      simp only [siteMarginal, sampledAtomicSites, Fin.append_right]
      exact sampledCellSites_pair_preserving d n ν i j (fun h => hij (congrArg (Fin.natAdd a) h))

def siteMeasure (d a n : ℕ) (x : Fin a → Rd d) (w : Fin a → ℝ)
    (ν : Fin n → FiniteMeasure (Rd d)) (i : Fin (a+n)) : Measure (Rd d) :=
  ENNReal.ofReal (sampledAtomicWeights d a n w ν i) • siteMarginal d a n x ν i

theorem sum_siteMeasure (d a n : ℕ) (x : Fin a → Rd d) (w : Fin a → ℝ)
    (ν : Fin n → FiniteMeasure (Rd d)) :
    (∑ i, siteMeasure d a n x w ν i) = samplingRoundingInput d a n x w ν := by
  simp only [Fin.sum_univ_add, siteMeasure, siteMarginal, sampledAtomicWeights, Fin.append_left,
    Fin.append_right, samplingRoundingInput, weightedAtomicMeasure, cellMeasureSum, ENNReal.ofReal_coe_nnreal]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (fun v : FiniteMeasure (Rd d) => (v : Measure (Rd d))) (ν i).self_eq_mass_smul_normalize.symm)

instance (d a n : ℕ) (x : Fin a → Rd d) (w : Fin a → ℝ) (ν : Fin n → FiniteMeasure (Rd d))
    (i : Fin (a+n)) : IsFiniteMeasure (siteMeasure d a n x w ν i) := by
  have hi : IsProbabilityMeasure (siteMarginal d a n x ν i) := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp only [siteMarginal, Fin.append_left]; infer_instance
    · intro j; simp only [siteMarginal, Fin.append_right]; infer_instance
  refine ⟨?_⟩
  simp [siteMeasure, Measure.smul_apply]

theorem sampledRoundingMarks_pair_le (d a n k : ℕ) (r : ℝ)
    (x : Fin a → Rd d) (w : Fin a → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ν : Fin n → FiniteMeasure (Rd d)) (hmass : ∀ i, (ν i).mass ≤ 1)
    (i j : Fin (a+n)) (hij : i ≠ j) (g : Rd d × Rd d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (p.2 i * p.2 j) *
      g (sampledAtomicSites d a n x ν p.1 i, sampledAtomicSites d a n x ν p.1 j)
      ∂sampledRoundingMarks d a n k r x w ν) ≤
      ∫⁻ z, g z ∂(siteMeasure d a n x w ν i).prod (siteMeasure d a n x w ν j) := by
  let f := fun (u : Fin n → unitInterval) =>
    g (sampledAtomicSites d a n x ν u i, sampledAtomicSites d a n x ν u j)
  have hp := sampledAtomicSites_pair_preserving d a n x ν i j hij
  have hf : Measurable f := hg.comp hp.measurable
  have hv : Measurable (fun v : Fin (a+n) → ℝ => ENNReal.ofReal (v i * v j)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
  rw [sampledRoundingMarks, Measure.lintegral_compProd
    (f := fun p : (Fin n → unitInterval) × (Fin (a+n) → ℝ) => ENNReal.ofReal (p.2 i * p.2 j) * f p.1)
    ((hv.comp measurable_snd).mul (hf.comp measurable_fst))]
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (sampledAtomicWeights d a n w ν i *
        sampledAtomicWeights d a n w ν j) * f u ∂uniformCellMarks n := by
      apply lintegral_mono
      intro u
      dsimp only
      rw [lintegral_mul_const (f u) hv]
      exact mul_le_mul_left (multiscaleRoundingLaw_product_lintegral_le _ _ _
        (sampledAtomicWeights_valid d a n w hw ν hmass) i j hij) _
    _ = _ := by
      rw [lintegral_const_mul _ hf, show (∫⁻ u, f u ∂uniformCellMarks n) = _ from hp.lintegral_comp hg]
      have hi : SFinite (siteMarginal d a n x ν i) := by
        refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [siteMarginal, Fin.append_left, Fin.append_right] <;> infer_instance
      have hj : SFinite (siteMarginal d a n x ν j) := by
        refine Fin.addCases ?_ ?_ j <;> intro l <;> simp only [siteMarginal, Fin.append_left, Fin.append_right] <;> infer_instance
      simp only [siteMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
        lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (sampledAtomicWeights_valid d a n w hw ν hmass i).1,
        mul_assoc, mul_left_comm]

/-- The actual mixed marks used in the repaired cube preserve pair domination
for nonnegative kernels vanishing on the diagonal. -/
theorem sampledRoundingMarks_offsite_le (d a n k : ℕ) (r : ℝ)
    (x : Fin a → Rd d) (w : Fin a → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (ν : Fin n → FiniteMeasure (Rd d)) (hmass : ∀ i, (ν i).mass ≤ 1)
    (g : Rd d × Rd d → ℝ≥0∞) (hg : Measurable g) (hdiag : ∀ x, g (x,x) = 0) :
    (∫⁻ p, ∫⁻ z, g z ∂(sampledRoundedMeasure d a n x ν p).prod
      (sampledRoundedMeasure d a n x ν p) ∂sampledRoundingMarks d a n k r x w ν) ≤
      ∫⁻ z, g z ∂(samplingRoundingInput d a n x w ν).prod (samplingRoundingInput d a n x w ν) := by
  let A (i j : Fin (a+n)) (p : (Fin n → unitInterval) × (Fin (a+n) → ℝ)) :=
    ENNReal.ofReal (p.2 i) * ENNReal.ofReal (p.2 j) *
      g (sampledAtomicSites d a n x ν p.1 i, sampledAtomicSites d a n x ν p.1 j)
  have hA (i j : Fin (a+n)) : Measurable (A i j) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))).mul
      (hg.comp ((((measurable_pi_apply i).comp (measurable_sampledAtomicSites d a n x ν)).comp
        measurable_fst).prodMk (((measurable_pi_apply j).comp (measurable_sampledAtomicSites d a n x ν)).comp
          measurable_fst)))
  have hbg : (samplingRoundingInput d a n x w ν).prod (samplingRoundingInput d a n x w ν) =
      ∑ i, ∑ j, (siteMeasure d a n x w ν i).prod (siteMeasure d a n x w ν j) := by
    rw [← sum_siteMeasure]
    simp_rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.prod_sum_right]
  simp only [sampledRoundedMeasure, weightedAtomicMeasure_prod, hbg, lintegral_finsetSum_measure,
    lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  change (∫⁻ p, ∑ i, ∑ j, A i j p ∂_) ≤ _
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hA i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_finsetSum _ (fun j _ => hA i j)]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simp [A,hdiag]
  · refine le_trans (lintegral_mono (fun p => ?_)) (sampledRoundingMarks_pair_le d a n k r
      x w hw ν hmass i j hij g hg)
    apply mul_le_mul_left
    by_cases h : 0 ≤ p.2 i
    · rw [ENNReal.ofReal_mul h]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]


/-- Exact increment of the expected logarithmic cost against any fixed
background. The mixed terms cancel because the mean measure is preserved. -/
theorem expected_log_increment (d n : ℕ) (Q : Measure (Fin n → Rd d))
    [IsProbabilityMeasure Q] (ρ β : Measure (Rd d)) [IsFiniteMeasure ρ] [IsFiniteMeasure β]
    (hmean : tupleMeanMeasure d n Q = ρ)
    (hpair : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (tupleOrderedPairMean d n Q))
    (hmix : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (ρ.prod β)) :
    Integrable (fun x => tupleDiscrepancyCross d n n β β (logKernel d) (x,x)) Q ∧
      (∫ x, tupleDiscrepancyCross d n n β β (logKernel d) (x,x) ∂Q) -
        finiteDiscrepancyCross d (logKernel d) ρ β ρ β =
      (∫ z, logKernel d z.1 z.2 ∂tupleOrderedPairMean d n Q) -
        ∫ z, logKernel d z.1 z.2 ∂ρ.prod ρ := by
  let A (x : Fin n → Rd d) := ∑ i, ∑ j ∈ Finset.univ.erase i, logKernel d (x i) (x j)
  let B (x : Fin n → Rd d) := ∑ i, ∫ b, logKernel d (x i) b ∂β
  let C := ∫ z : Rd d × Rd d, logKernel d z.1 z.2 ∂β.prod β
  have hs (x y : Rd d) : logKernel d x y = logKernel d y x :=
    congrArg (fun r => -Real.log r) (norm_sub_rev x y)
  have hA := integral_tupleOrderedPairMean d n Q _ hpair
  have hB' : Integrable (fun a => ∫ b, logKernel d a b ∂β) (tupleMeanMeasure d n Q) := by
    rw [hmean]; exact hmix.integral_prod_left
  have hB : Integrable B Q := tupleMeanMeasure_integrable_sum d n Q _ hB'
  have hBmean : (∫ x, B x ∂Q) = ∫ z : Rd d × Rd d, logKernel d z.1 z.2 ∂ρ.prod β := by
    dsimp only [B]
    rw [tupleMeanMeasure_integral_sum d n Q _ hB', hmean, ← integral_prod _ hmix]
  have hform (x : Fin n → Rd d) : tupleDiscrepancyCross d n n β β (logKernel d) (x,x) =
      A x - B x - B x + C := by
    have hsum (i : Fin n) :
        ∑ j : Fin n, logKernel d (x i) (x j) = ∑ j ∈ Finset.univ.erase i, logKernel d (x i) (x j) :=
      (Finset.sum_erase Finset.univ (f := fun j => logKernel d (x i) (x j)) (a := i)
        (by simp)).symm
    have hsym (i : Fin n) : (fun b => logKernel d b (x i)) = (fun b => logKernel d (x i) b) :=
      funext fun b => hs b (x i)
    simp only [tupleDiscrepancyCross, integral_tupleCounting, Prod.fst, Prod.snd, hsum, hsym, A, B, C]
  have hAB : Integrable (fun x => A x - B x) Q := hA.1.sub hB
  have hABB : Integrable (fun x => A x - B x - B x) Q := hAB.sub hB
  simp_rw [hform]
  refine ⟨hABB.add (integrable_const _), ?_⟩
  rw [integral_add hABB (integrable_const C), integral_sub hAB hB, integral_sub hA.1 hB,
    integral_const, probReal_univ, one_smul, hBmean]
  have hAm : (∫ x, A x ∂Q) = ∫ z, logKernel d z.1 z.2 ∂tupleOrderedPairMean d n Q := hA.2
  rw [hAm, finiteDiscrepancyCross, Riesz.Analysis.integral_symmetric_kernel _ hs β ρ]
  dsimp only [C]
  ring

end SphericalRiesz.LogCube
