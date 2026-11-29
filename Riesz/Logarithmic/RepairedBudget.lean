import Riesz.Logarithmic.CubeRounding

noncomputable section
open MeasureTheory ProbabilityTheory RieszShowcase Riesz.Negative Riesz.Configuration
open scoped ENNReal Classical ProbabilityTheory

namespace SphericalRiesz.LogCube

/-- The ordered pair measure of the actual mixed atom/diffuse output is dominated by the
product of its input measure with itself. -/
theorem repaired_tuple_pair_le (d a m k M : ℕ) (r : ℝ) (x : Fin a → Rd d) (w : Fin a → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (ν : FiniteMeasure (Rd d))
    (hmass : ∀ i, (halfUnitDiffuseMeasures d m ν i).mass ≤ 1)
    (Q : Measure (Fin M → Rd d))
    (hinj : ∀ᵐ y ∂Q, Function.Injective y)
    (hmap : Q.map (tupleCounting d M) =
      (randomRepairedInputMarks (halfUnitDiffuseCount d m)).map
        (randomRepairedHalfUnitBranch d a m k r x w ν)) :
    let I := samplingRoundingInput d a (halfUnitDiffuseCount d m) x w (halfUnitDiffuseMeasures d m ν)
    tupleOrderedPairMean d M Q ≤ I.prod I := by
  dsimp only
  let n := halfUnitDiffuseCount d m
  let νs := halfUnitDiffuseMeasures d m ν
  let marks := sampledRoundingMarks d a n k r x w νs
  let F := sampledRoundedMeasure d a n x νs
  letI : ∀ p, IsFiniteMeasure (F p) := fun p => inferInstanceAs (IsFiniteMeasure
    (weightedAtomicMeasure d (a+n) (sampledAtomicSites d a n x νs p.1) p.2))
  have hmap' : Q.map (tupleCounting d M) = marks.map F :=
    hmap.trans (randomRepairedHalfUnitBranch_map d a m k r x w ν)
  apply tupleOrderedPairMean_le_of_lintegral_le
  intro g hg
  let g₀ (z : Rd d × Rd d) := if z.1 = z.2 then 0 else g z
  have hg₀ : Measurable g₀ := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const hg
  have hΓ : ∀ᵐ μ ∂Q.map (tupleCounting d M), IsSimpleConfiguration d μ :=
    (ae_map_iff (measurable_tupleCounting _ _).aemeasurable (measurableSet_isSimpleConfiguration d)).mpr
      (hinj.mono fun y hy => tupleCounting_simple d M y hy)
  have hwin := aemeasurable_windowPairIntegral_of_simple d _ hΓ g hg
  calc
    _ = ∫⁻ y, windowPairIntegral d g (tupleCounting d M y) ∂Q :=
      lintegral_congr_ae (hinj.mono fun y hy => (tupleCounting_offSite_lintegral d M y hy g).symm)
    _ = ∫⁻ μ, windowPairIntegral d g μ ∂Q.map (tupleCounting d M) :=
      (lintegral_map' hwin (measurable_tupleCounting _ _).aemeasurable).symm
    _ = ∫⁻ p, windowPairIntegral d g (F p) ∂marks := by
      rw [hmap']
      exact lintegral_map' (hmap' ▸ hwin) (measurable_sampledRoundedMeasure d a n x νs).aemeasurable
    _ = ∫⁻ p, ∫⁻ z, g₀ z ∂(F p).prod (F p) ∂marks :=
      lintegral_congr fun p => (lintegral_prod g₀ hg₀.aemeasurable).symm
    _ ≤ ∫⁻ z, g₀ z ∂(samplingRoundingInput d a n x w νs).prod (samplingRoundingInput d a n x w νs) :=
      sampledRoundingMarks_offsite_le d a n k r x w hw νs hmass g₀ hg₀ (fun _ => if_pos rfl)
    _ ≤ _ := lintegral_mono fun z => by simp [g₀]; split <;> simp

/-- The finite input has integrable logarithmic self-interactions. Its atomic part is a
submeasure of a tuple and its diffuse part has uniformly bounded density on the cube. -/
theorem repaired_self_integrable (d m a : ℕ) (hd : 2 ≤ d)
    (χ h : Rd d → ℝ) (μ : Measure (Rd d)) (x : Fin a → Rd d)
    (hx : ∀ i, x i ∈ cube d (m : ℝ)) (hw : ∀ i, χ (x i) ≤ 1) :
    let I := (cubeLabeledRepairedInput d m a χ h μ x : Measure (Rd d))
    Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (I.prod I) := by
  dsimp only
  let T := tupleCounting d a x
  let V : Measure (Rd d) := volume.restrict (cube d (m:ℝ))
  let f := fun z : Rd d × Rd d => logKernel d z.1 z.2
  letI : IsFiniteMeasure T := tupleCounting_isFiniteMeasure d _ x
  letI : IsFiniteMeasure V := cube_background_isFiniteMeasure d m
  have hT : T (cube d (m:ℝ))ᶜ = 0 := (tupleCounting_compl_eq_zero_iff _ _ _ _ (measurableSet_cube _ _)).mpr hx
  have hV : V (cube d (m:ℝ))ᶜ = 0 := by simp [V, Measure.restrict_apply (measurableSet_cube _ _).compl]
  have hTV : Integrable f (T.prod V) := logKernel_prod_integrable_of_concentrated d hd _ _ Measure.restrict_le_self
    _ (cube_isBounded d _) hT hV
  have hVT : Integrable f (V.prod T) := by
    simpa only [f, Function.comp_def, Prod.fst_swap, Prod.snd_swap, logKernel, norm_sub_rev] using hTV.swap
  have hVV := logKernel_prod_integrable_of_concentrated d hd V V Measure.restrict_le_self
    _ (cube_isBounded d _) hV hV
  have hTT := tuple_product_integrable d a a x x f
  have hdom : (cubeLabeledRepairedInput d m a χ h μ x : Measure (Rd d)) ≤ T + (V+V) := by
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i _
      calc
        ENNReal.ofReal (χ (x i)) • Measure.dirac (x i) ≤ (1 : ℝ≥0∞) • Measure.dirac (x i) :=
          by
            apply Measure.le_iff.mpr
            intro S hS
            simp only [Measure.smul_apply, smul_eq_mul]
            exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal (hw i)).trans_eq ENNReal.ofReal_one) _
        _ = _ := one_smul _ _
    · change cubeRepairedDiffuseMeasure d m χ h μ ≤ V+V
      simpa only [V, two_smul] using cubeRepairedDiffuseMeasure_le d m χ h μ
  apply Integrable.mono_measure _ (Measure.prod_mono hdom hdom)
  simp only [Measure.prod_add, Measure.add_prod, integrable_add_measure]
  exact ⟨⟨hTT, hVT, hVT⟩, ⟨hTV, hVV, hVV⟩, hTV, hVV, hVV⟩

/-- Expected log cost of the genuine conditional repaired output. Only the geometric
hypotheses of a good input are required. The coefficient is the certified unit-power
rounding budget. -/
theorem repaired_log_budget (d m a k : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 1 ≤ r)
    (hsize : (m:ℝ) = (2:ℝ)^k*r) (χ h : Rd d → ℝ) (δ H : ℝ)
    (hi : CubeRepairInputHypotheses d m χ h δ H) (μ : Measure (Rd d))
    (hg : μ ∈ cubeRepairGoodEvent d m χ δ H) (x : Fin a → Rd d)
    (hinj : Function.Injective x) (hl : tupleCounting d a x = μ.restrict (cube d (m:ℝ))) :
    let ν := cubeRepairedDiffuse d m χ h μ
    let I := cubeLabeledRepairedInput d m a χ h μ x
    let β := volume.restrict (cube d (m:ℝ))
    let F := randomRepairedHalfUnitBranch d a m k r x (fun i => χ (x i)) ν
    let Z := randomRepairedInputMarks (halfUnitDiffuseCount d m)
    Integrable (fun p => measureEnergy d m (F p)) Z ∧
      (∫ p, measureEnergy d m (F p) ∂Z) ≤
        finiteDiscrepancyCross d (logKernel d) I β I β +
        (8*(Real.sqrt d*(1/2)) + 2*cubeRoundingConstant d 1) *
          (r*(totalFractionalBudget (fun i => χ (x i)) + (ν.mass:ℝ)) + (m:ℝ)^d*r^(1-(d:ℝ))) := by
  dsimp only
  let S := cube d (m:ℝ)
  let β : Measure (Rd d) := volume.restrict S
  let ν := cubeRepairedDiffuse d m χ h μ
  let I := cubeLabeledRepairedInput d m a χ h μ x
  let F := randomRepairedHalfUnitBranch d a m k r x (fun i => χ (x i)) ν
  let Z := randomRepairedInputMarks (halfUnitDiffuseCount d m)
  letI : IsProbabilityMeasure Z := inferInstanceAs (IsProbabilityMeasure
    (randomRepairedInputMarks (halfUnitDiffuseCount d m)))
  letI : IsFiniteMeasure β := cube_background_isFiniteMeasure d m
  letI : ∀ p, IsFiniteMeasure (F p) := fun p => inferInstanceAs (IsFiniteMeasure
    (weightedAtomicMeasure d (a+halfUnitDiffuseCount d m) (sampledAtomicSites d a
      (halfUnitDiffuseCount d m) x (halfUnitDiffuseMeasures d m ν) p.1)
      (randomRepairedInputState d a (halfUnitDiffuseCount d m) k r x
        (fun i => χ (x i)) (halfUnitDiffuseMeasures d m ν) p).2))
  have hF : Measurable F := measurable_randomRepairedInputBranch d a
    (halfUnitDiffuseCount d m) k r x (fun i => χ (x i)) (halfUnitDiffuseMeasures d m ν)
  have hS : MeasurableSet S := measurableSet_cube d (m:ℝ)
  have hbd := cube_isBounded d (m:ℝ)
  have hspec := randomRepairedHalfUnitBranch_cube_input d m a k hd r (zero_lt_one.trans_le hr)
    hsize χ h δ H hi μ hg x hinj hl
  obtain ⟨hx,hw,hweighted,_⟩ := cubeRepairedDiffuse_labeled_inputs d m a χ h δ H hi μ hg x hl
  have hmean (D : Set (Rd d)) (hD : MeasurableSet D) : (∫⁻ p, F p D ∂Z) = (I : Measure (Rd d)) D := by
    change _ = (weightedAtomicMeasure d a x (fun i => χ (x i)) + (ν : Measure (Rd d))) D
    simpa only [F,ν,Z,hweighted] using hspec.2 D hD
  have hmass : (I : Measure (Rd d)) Set.univ = (m^d : ℕ) := by
    rw [← hmean Set.univ MeasurableSet.univ, lintegral_congr_ae (hspec.1.mono (fun p hp => hp.1.2))]
    simp [Z]
  have hI : (I : Measure (Rd d)) Sᶜ = 0 := by
    rw [← hmean Sᶜ hS.compl, lintegral_congr_ae (hspec.1.mono (fun p hp => hp.2)), lintegral_zero]
  obtain ⟨L,hL⟩ := Metric.isBounded_iff.mp hbd
  have hdia (y) (hy:y∈S) (z) (hz:z∈S) : ‖y-z‖ ≤ L := by simpa only [dist_eq_norm] using hL hy hz
  obtain ⟨Q,hQ,hgood,hmap,hm,_,he⟩ := exists_tuple_law_recording_map Z d (m^d) 1 L
    zero_lt_one one_lt_two F hF I hmass S hS hI hdia hspec.1
    (fun D hD => (hmean D hD).trans (I.ennreal_coeFn_eq_coeFn_toMeasure D).symm)
  letI : IsProbabilityMeasure Q := hQ
  have hms := (halfUnitDiffuseMeasures_sampling_inputs d m hd ν (ENNReal.ofReal (δ/2))
    (ENNReal.ofReal_pos.mpr (half_pos hi.slack_pos))
    (cubeRepairedDiffuse_lower_on_good d m χ h δ H hi μ hg) (cubeRepairedDiffuseMeasure_le d m χ h μ)).2.1
  have hpair : tupleOrderedPairMean d (m^d) Q ≤ (I : Measure (Rd d)).prod (I : Measure (Rd d)) := by
    simpa only [samplingRoundingInput_cubeRepaired, ν, I] using
      repaired_tuple_pair_le d a m k (m^d) r x (fun i => χ (x i)) hw ν hms Q
        (hgood.mono fun _ hy => hy.1) hmap
  have hmix := logKernel_prod_integrable_of_concentrated d hd (I : Measure (Rd d)) β Measure.restrict_le_self
    S hbd hI (by simp [β,Measure.restrict_apply hS.compl])
  have hself := repaired_self_integrable d m a hd χ h μ x hx (fun i => (hw i).2)
  obtain ⟨hQi,hval⟩ := expected_log_increment d (m^d) Q I β hm (hself.mono_measure hpair) hmix
  have hrw : (measureEnergy d m) ∘ tupleCounting d (m^d) =ᵐ[Q]
      fun y => tupleDiscrepancyCross d (m^d) (m^d) β β (logKernel d) (y,y) :=
    hgood.mono fun y hy => measureEnergy_tuple d m hd y hy.2
  have hpr : MeasurePreserving F Z (Z.map F) := ⟨hF,rfl⟩
  have hIi : Integrable (measureEnergy d m) (Z.map F) := by
    rw [← hmap]
    exact (integrable_map_measure (measureEnergy_measurable d m).aestronglyMeasurable
      (measurable_tupleCounting d (m^d)).aemeasurable).mpr (hQi.congr hrw.symm)
  refine ⟨hpr.integrable_comp_of_integrable hIi,?_⟩
  have htransfer : (∫ p, measureEnergy d m (F p) ∂Z) =
      ∫ y, tupleDiscrepancyCross d (m^d) (m^d) β β (logKernel d) (y,y) ∂Q := by
    rw [← integral_map_of_stronglyMeasurable hF (measureEnergy_measurable d m), ← hmap,
      integral_map_of_stronglyMeasurable (measurable_tupleCounting d _) (measureEnergy_measurable d m)]
    exact integral_congr_ae hrw
  have hdist := independentTuple_rpow_kernel_integrable d (m^d) (m^d) 1 zero_lt_one.le Q Q S hS hbd
    (hgood.mono fun _ hy => hy.2) (hgood.mono fun _ hy => hy.2)
  simp only [Real.rpow_one,hm] at hdist
  have hcost := (log_pair_deficit_le_distance d _ _ hpair hself hdist).trans_eq
    (expected_unit_power_energy_eq_deficit d (m^d) Q I hm S hS hbd
      (hgood.mono fun _ hy => hy.2) hpair).symm
  have hbudget := (randomRepairedHalfUnitBranch_expected_error_le d m a k hd r 1 hr zero_lt_one
    one_lt_two hsize χ h δ H hi μ hg x hinj hl).2
  simp only [sampledRoundingDiscrepancy, samplingRoundingInput_cubeRepaired, Real.rpow_one,div_one] at hbudget
  rw [htransfer]
  exact (sub_le_iff_le_add'.mp (hval.trans_le (hcost.trans (he.trans_le hbudget))))

end SphericalRiesz.LogCube
