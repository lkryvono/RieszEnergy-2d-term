import Riesz.Negative.SphericalResidual

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace Riesz.Negative

/-- A binary transfer increases at most one coordinate and decreases its partner.
Thus the covariance of any two distinct output coordinates is nonpositive. -/
theorem pairTransfer_product_le {n : ℕ} (p : Fin n × Fin n) (w : Fin n → ℝ)
    (hp : p.1 ≠ p.2)
    (h : 0 < w p.1 ∧ w p.1 < 1 ∧ 0 < w p.2 ∧ w p.2 < 1)
    (i j : Fin n) (hij : i ≠ j) :
    pairTransferProbUp p w * (pairTransferUp p w i * pairTransferUp p w j) +
      pairTransferProbDown p w * (pairTransferDown p w i * pairTransferDown p w j) ≤
      w i * w j := by
  have hsign :
      (pairTransferUp p w i - pairTransferDown p w i) *
      (pairTransferUp p w j - pairTransferDown p w j) ≤ 0 := by
    simp only [pairTransferUp, pairTransferDown, transferWeights]
    split_ifs <;> first | grind | nlinarith [sq_nonneg (roundingUp (w p.1) (w p.2) + roundingDown (w p.1) (w p.2))]
  obtain ⟨hu, hv, hsum⟩ := pairTransferProb_nonneg_sum p w h
  have hi := pairTransfer_coordinate_mean p w hp h i
  have hj := pairTransfer_coordinate_mean p w hp h j
  have hcov := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv) hsign
  calc
    _ = w i * w j + pairTransferProbUp p w * pairTransferProbDown p w *
        ((pairTransferUp p w i - pairTransferDown p w i) *
         (pairTransferUp p w j - pairTransferDown p w j)) := by
      conv_rhs => rw [← hi, ← hj]
      linear_combination -(pairTransferProbUp p w * pairTransferUp p w i * pairTransferUp p w j +
        pairTransferProbDown p w * pairTransferDown p w i * pairTransferDown p w j) * hsum
    _ ≤ _ := by linarith only [hcov]

/-- Negative pair correlation survives any finite masked pair schedule. -/
theorem scheduledRoundingLaw_product_le {n : ℕ}
    (enabled : Fin n × Fin n → Bool) (ps : List (Fin n × Fin n))
    (w : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∫ v, v i * v j ∂scheduledRoundingLaw enabled ps w) ≤ w i * w j := by
  induction ps generalizing w with
  | nil => simp [scheduledRoundingLaw]
  | cons p ps ih =>
    by_cases h : pairCanRound enabled p w
    · rw [integral_scheduledRoundingLaw_cons enabled p ps w h]
      obtain ⟨hu, hv, -⟩ := pairTransferProb_nonneg_sum p w h.2.2
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) hu)
          (mul_le_mul_of_nonneg_left (ih _) hv)).trans
        (pairTransfer_product_le p w h.2.1 h.2.2 i j hij)
    · simpa only [scheduledRoundingLaw, if_neg h] using ih w

/-- Distinct occupied sites in the multiscale rounding law are negatively correlated,
uniformly over every mask. -/
theorem multiscaleRoundingLaw_product_le {n : ℕ} (k : ℕ) (masks : RoundingMasks n)
    (w : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∫ v, v i * v j ∂multiscaleRoundingLaw k masks w) ≤ w i * w j := by
  induction k generalizing masks w with
  | zero => simp [multiscaleRoundingLaw]
  | succ k ih =>
    rw [integral_multiscaleRoundingLaw_succ k masks w (fun v => v i * v j) ((measurable_pi_apply i).mul (measurable_pi_apply j))]
    exact (integral_mono (integrable_scheduledRoundingLaw _ _ _ _)
      (integrable_scheduledRoundingLaw _ _ _ _) (ih _)).trans
      (scheduledRoundingLaw_product_le _ _ w i j hij)


theorem multiscaleRoundingLaw_product_lintegral_le {n : ℕ} (k : ℕ) (masks : RoundingMasks n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (i j : Fin n) (hij : i ≠ j) :
    (∫⁻ v, ENNReal.ofReal (v i * v j) ∂multiscaleRoundingLaw k masks w) ≤
      ENNReal.ofReal (w i * w j) :=
  (ofReal_integral_eq_lintegral_ofReal
    (integrable_multiscaleRoundingLaw k masks w (fun v => v i * v j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)))
    ((multiscaleRoundingLaw_preserves k masks w hw).mono
      (fun _ hv => mul_nonneg (hv.1 i).1 (hv.1 j).1))).symm.le.trans
    (ENNReal.ofReal_le_ofReal (multiscaleRoundingLaw_product_le k masks w i j hij))

open RieszShowcase

/-- Distinct sampled cells have the product of their normalized laws. -/
theorem sampledCellSites_pair_preserving (d n : ℕ) (ν : Fin n → FiniteMeasure (Rd d))
    (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (fun u => (sampledCellSites d n ν u i, sampledCellSites d n ν u j))
      (uniformCellMarks n) (((ν i).normalize : Measure (Rd d)).prod ((ν j).normalize : Measure (Rd d))) :=
  (show MeasurePreserving (fun x : Fin n → Rd d => (x i, x j))
    (Measure.pi (fun l => ((ν l).normalize : Measure (Rd d)))) _ from
      ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
        pointFamily_pair_map d n _ i j hij⟩).comp
    ⟨measurable_sampledCellSites d n ν, sampledCellSites_map d n ν⟩

/-- For any nonnegative measurable two-point kernel, the expected contribution of two
distinct residual cells is at most its integral against the cells' product measure.
The rounding masks may depend on every sampled point. -/
theorem residualSamplingRoundingMarks_pair_le (d n k : ℕ) (ν : Fin n → FiniteMeasure (Rd d))
    (hmass : ∀ i, (ν i).mass ≤ 1)
    (masks : ResidualSamplingMarks n → RoundingMasks n) (hmasks : Measurable masks)
    (i j : Fin n) (hij : i ≠ j) (g : Rd d × Rd d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (p.2 i * p.2 j) *
      g (sampledCellSites d n ν p.1 i, sampledCellSites d n ν p.1 j)
      ∂residualSamplingRoundingMarks d n k ν masks hmasks) ≤
      ∫⁻ z, g z ∂((ν i : Measure (Rd d)).prod (ν j : Measure (Rd d))) := by
  let f : ResidualSamplingMarks n → ℝ≥0∞ := fun u =>
    g (sampledCellSites d n ν u i, sampledCellSites d n ν u j)
  have hp := sampledCellSites_pair_preserving d n ν i j hij
  have hf : Measurable f := hg.comp hp.measurable
  have hv : Measurable (fun v : Fin n → ℝ => ENNReal.ofReal (v i * v j)) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
  rw [residualSamplingRoundingMarks, Measure.lintegral_compProd
    (f := fun p : ResidualSamplingMarks n × (Fin n → ℝ) => ENNReal.ofReal (p.2 i * p.2 j) * f p.1)
    ((hv.comp measurable_snd).mul (hf.comp measurable_fst))]
  change (∫⁻ u, ∫⁻ v, ENNReal.ofReal (v i * v j) * f u
    ∂multiscaleRoundingLaw (k + 1) (masks u) (residualSamplingWeights d n ν)
    ∂uniformCellMarks n) ≤ _
  calc
    _ ≤ ∫⁻ u, ENNReal.ofReal (residualSamplingWeights d n ν i *
        residualSamplingWeights d n ν j) * f u ∂uniformCellMarks n := by
      apply lintegral_mono
      intro u
      dsimp only
      rw [lintegral_mul_const (f u) hv]
      exact mul_le_mul_left (multiscaleRoundingLaw_product_lintegral_le _ _ _
        (residualSamplingWeights_valid d n ν hmass) i j hij) _
    _ = _ := by
      rw [lintegral_const_mul _ hf, show (∫⁻ u, f u ∂uniformCellMarks n) = _
        from hp.lintegral_comp hg]
      have hμ (l : Fin n) : (ν l : Measure (Rd d)) =
          ((ν l).mass : ℝ≥0∞) • ((ν l).normalize : Measure (Rd d)) := by
        exact congrArg (fun a : FiniteMeasure (Rd d) => (a : Measure (Rd d)))
          (ν l).self_eq_mass_smul_normalize
      rw [hμ i, hμ j, Measure.prod_smul_left, Measure.prod_smul_right]
      simp [residualSamplingWeights, lintegral_smul_measure, ENNReal.ofReal_mul, mul_assoc]


/-- The expected two-point measure, restricted to distinct sites, is bounded by
the product of the exact background measure with itself. -/
theorem residualSamplingRoundingMarks_offsite_le (d n k : ℕ)
    (ν : Fin n → FiniteMeasure (Rd d)) (hmass : ∀ i, (ν i).mass ≤ 1)
    (masks : ResidualSamplingMarks n → RoundingMasks n) (hmasks : Measurable masks)
    (g : Rd d × Rd d → ℝ≥0∞) (hg : Measurable g) (hdiag : ∀ x, g (x,x) = 0) :
    (∫⁻ p, ∫⁻ z, g z ∂((residualSampledMeasure d n ν p).prod
        (residualSampledMeasure d n ν p)) ∂residualSamplingRoundingMarks d n k ν masks hmasks) ≤
      ∫⁻ z, g z ∂((cellMeasureSum d n ν).prod (cellMeasureSum d n ν)) := by
  let A (i j : Fin n) (p : ResidualSamplingMarks n × (Fin n → ℝ)) :=
    ENNReal.ofReal (p.2 i) * ENNReal.ofReal (p.2 j) *
      g (sampledCellSites d n ν p.1 i, sampledCellSites d n ν p.1 j)
  have hA (i j : Fin n) : Measurable (A i j) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))).mul
      (hg.comp ((((measurable_pi_apply i).comp (measurable_sampledCellSites d n ν)).comp
        measurable_fst).prodMk (((measurable_pi_apply j).comp (measurable_sampledCellSites d n ν)).comp
          measurable_fst)))
  have hbg : (cellMeasureSum d n ν).prod (cellMeasureSum d n ν) =
      ∑ i, ∑ j, (ν i : Measure (Rd d)).prod (ν j : Measure (Rd d)) := by
    unfold cellMeasureSum
    simp_rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.prod_sum_right]
  simp only [residualSampledMeasure, weightedAtomicMeasure_prod,
    hbg, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
  change (∫⁻ p, ∑ i, ∑ j, A i j p ∂_) ≤ _
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hA i j))]
  apply Finset.sum_le_sum
  intro i _
  rw [lintegral_finsetSum _ (fun j _ => hA i j)]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    simp [A, hdiag]
  · refine le_trans (lintegral_mono (fun p => ?_)) (residualSamplingRoundingMarks_pair_le
      d n k ν hmass masks hmasks i j hij g hg)
    apply mul_le_mul_left
    by_cases h : 0 ≤ p.2 i
    · rw [ENNReal.ofReal_mul h]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]

end Riesz.Negative
