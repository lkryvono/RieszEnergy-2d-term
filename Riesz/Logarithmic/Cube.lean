import Riesz.Negative.CubeTiling
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Balanced logarithmic energies in finite Euclidean cubes -/

noncomputable section

open MeasureTheory Filter RieszShowcase Riesz.Negative
open scoped Topology

namespace SphericalRiesz.LogCube

/-- The zero-diagonal extension uses the Lean convention `Real.log 0 = 0`. -/
def logKernel (d : ℕ) (x y : Rd d) : ℝ := -Real.log ‖x-y‖

@[simp] theorem logKernel_self (d : ℕ) (x : Rd d) : logKernel d x x = 0 := by
  simp [logKernel]

/-- Centered energy of a labeled configuration in a cube of side `m`. -/
def energy (d m : ℕ) (x : Fin (m^d) → Rd d) : ℝ :=
  tupleDiscrepancyCross d (m^d) (m^d)
    (volume.restrict (cube d (m : ℝ))) (volume.restrict (cube d (m : ℝ)))
    (logKernel d) (x,x)

/-- All finite expected energies. The explicit integrability condition
excludes the Bochner integral's default value on a nonintegrable law. -/
def energyValues (d m : ℕ) : Set ℝ :=
  {r | ∃ Q : Measure (Fin (m^d) → Rd d), TupleBalancedAdmissible d m Q ∧
    Integrable (energy d m) Q ∧ r = ∫ x, energy d m x ∂Q}

def bLog (d m : ℕ) : ℝ := sInf (energyValues d m)

def densityValues (d : ℕ) (B : ℕ → ℝ) : Set ℝ :=
  {r | ∃ m : ℕ, 1 ≤ m ∧ r = B m / (m : ℝ)^d}

def bStar (d : ℕ) : ℝ := sInf (densityValues d (bLog d))

theorem cubeTiling_normalized_budget_tendsto (d m : ℕ) (B : ℕ → ℝ) (hm : 0 < m) :
    Tendsto (fun M : ℕ =>
      ((((M / m) ^ d : ℕ) : ℝ) * B m +
        ((M ^ d - ((M / m) * m) ^ d : ℕ) : ℝ) * B 1) / (M : ℝ) ^ d)
      atTop (𝓝 (B m / (m : ℝ) ^ d)) := by
  have hratio : Tendsto (fun M : ℕ => ((M / m : ℕ) : ℝ) / (M : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
    have h : Tendsto (fun M : ℕ => (1 - ((M % m : ℕ) : ℝ) / (M : ℝ)) / (m : ℝ))
        atTop (𝓝 (1 / (m : ℝ))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub (tendsto_mod_div_atTop_nhds_zero_nat hm)).div_const (m : ℝ)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    have hdiv : ((M % m : ℕ) : ℝ) + (m : ℝ) * ((M / m : ℕ) : ℝ) = (M : ℝ) := by
      exact_mod_cast Nat.mod_add_div M m
    field_simp [(Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne', (Nat.cast_pos.mpr hM : (0 : ℝ) < M).ne']
    linarith
  have hbudget : Tendsto (fun M : ℕ =>
      (((M / m : ℕ) : ℝ) / (M : ℝ)) ^ d * B m +
        (1 - (((M / m : ℕ) : ℝ) / (M : ℝ)) ^ d * (m : ℝ) ^ d) * B 1)
      atTop (𝓝 (B m / (m : ℝ) ^ d)) := by
    simpa [div_pow, hm.ne', div_eq_mul_inv, mul_comm] using
      ((hratio.pow d).mul_const (B m)).add
        (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
          ((hratio.pow d).mul_const ((m : ℝ) ^ d))).mul_const (B 1))
  apply hbudget.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.div_mul_le_self M m) d)]
  simp only [Nat.cast_pow, Nat.cast_mul, mul_pow, div_pow]
  field_simp [(pow_pos (Nat.cast_pos.mpr hM : (0 : ℝ) < M) d).ne']

/-- Passing from the all-size main-cell-plus-boundary estimate to the
thermodynamic limit. This applies with either sign of the cell energies. -/
theorem density_tendsto (d : ℕ) (B : ℕ → ℝ) (hbelow : BddBelow (densityValues d B))
    (htile : ∀ M m : ℕ, 0 < m → B M ≤ ((M / m)^d : ℕ) * B m +
      ((M^d - ((M / m)*m)^d : ℕ) : ℝ) * B 1) :
    Tendsto (fun M : ℕ => B M / (M : ℝ)^d) atTop (𝓝 (sInf (densityValues d B))) := by
  have hne : (densityValues d B).Nonempty := ⟨_, 1, le_rfl, rfl⟩
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact ha.trans_le (csInf_le hbelow ⟨M,hM,rfl⟩)
  · intro a ha
    obtain ⟨r, ⟨m,hm,rfl⟩, hr⟩ := (csInf_lt_iff hbelow hne).mp ha
    filter_upwards [(cubeTiling_normalized_budget_tendsto d m B hm).eventually (gt_mem_nhds hr)] with M hM
    exact (div_le_div_of_nonneg_right (htile M m hm) (by positivity)).trans_lt hM

/-- A finite measure in the first variable and a bounded-region Lebesgue
background in the second give absolute integrability of the singular kernel. -/
theorem logKernel_prod_integrable (d : ℕ) (hd : 2 ≤ d)
    (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν ≤ volume) (L : ℝ) (hL : 0 ≤ L)
    (hbound : ∀ᵐ p : Rd d × Rd d ∂μ.prod ν, ‖p.1 - p.2‖ ≤ L) :
    Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν) := by
  let g : Rd d → ℝ := (Metric.ball (0 : Rd d) (L+1)).indicator (fun z => ‖z‖⁻¹)
  have hball : IntegrableOn (fun z : Rd d => ‖z‖⁻¹) (Metric.ball 0 (L+1)) volume :=
    integrableOn_ball_of_norm_le_rpow
      (by simpa only [Rd, finrank_euclideanSpace_fin] using (by omega : 1 ≤ d))
      (α := 1) (by simp only [Rd, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d))
      (C := 1) (Eventually.of_forall (fun z => by simp [Real.rpow_neg_one, norm_inv]))
      measurable_norm.inv.aestronglyMeasurable
  have hg : Integrable g volume := hball.integrable_indicator Metric.isOpen_ball.measurableSet
  have hp : Integrable (fun p : Rd d × Rd d => g (p.2 - p.1)) (μ.prod volume) :=
    (measurePreserving_prod_sub μ (volume : Measure (Rd d))).integrable_comp_of_integrable
      (hg.comp_snd μ)
  have hmajor := (integrable_const (μ := μ.prod ν) L).add
    (hp.mono_measure (Measure.prod_mono le_rfl hν))
  refine hmajor.mono' ((Real.measurable_log.comp
    (measurable_fst.sub measurable_snd).norm).neg.aestronglyMeasurable) ?_
  filter_upwards [hbound] with p hp'
  have hrev := norm_sub_rev p.2 p.1
  have hmem : p.2 - p.1 ∈ Metric.ball (0 : Rd d) (L+1) := by
    rw [Metric.mem_ball, dist_zero_right, hrev]
    linarith
  change ‖-Real.log ‖p.1 - p.2‖‖ ≤ L + g (p.2 - p.1)
  simp only [norm_neg, Real.norm_eq_abs, g, Set.indicator_of_mem hmem, hrev]
  exact abs_le.mpr ⟨by linarith only [Real.neg_inv_le_log (norm_nonneg (p.1-p.2)), hL],
    by linarith only [Real.log_le_self (norm_nonneg (p.1-p.2)), hp', inv_nonneg.mpr (norm_nonneg (p.1-p.2))]⟩

theorem logKernel_prod_integrable_of_concentrated (d : ℕ) (hd : 2 ≤ d)
    (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ν ≤ volume) (S : Set (Rd d)) (hS : Bornology.IsBounded S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0) :
    Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν) := by
  obtain ⟨L,hL⟩ := Metric.isBounded_iff.mp hS
  exact logKernel_prod_integrable d hd μ ν hν (max L 0) (le_max_right _ _)
    (Riesz.Analysis.ae_distance_le_of_concentrated μ ν S _ hμS hνS
      (fun x hx y hy => (dist_eq_norm x y ▸ hL hx hy).trans (le_max_left _ _)))

/-- Cross terms between independent balanced cells vanish, even when their
closures touch. Only the self terms need a finite-cost hypothesis. -/
theorem cell_crossSum_expectation (d J : ℕ) (hd : 2 ≤ d) (n : Fin J → ℕ)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) [∀ j, IsProbabilityMeasure (Q j)]
    (S : Set (Rd d)) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hQ : ∀ j, ∀ᵐ x ∂Q j, ∀ i, x i ∈ S)
    (hmean : ∀ j, tupleMeanMeasure d (n j) (Q j) ≤ volume)
    (hself : ∀ j, Integrable (fun x => tupleDiscrepancyCross d (n j) (n j)
        (tupleMeanMeasure d (n j) (Q j)) (tupleMeanMeasure d (n j) (Q j))
        (logKernel d) (x,x)) (Q j)) :
    (∫ x, cellFamilyCrossSum d J n Q (logKernel d) x ∂Measure.pi Q) =
      ∑ j, ∫ x, tupleDiscrepancyCross d (n j) (n j)
        (tupleMeanMeasure d (n j) (Q j)) (tupleMeanMeasure d (n j) (Q j))
        (logKernel d) (x,x) ∂Q j := by
  exact cellFamilyCrossSum_expectation d J n Q (logKernel d)
    (fun i j => logKernel_prod_integrable_of_concentrated d hd _ _ (hmean j) S hbounded
      (tupleMeanMeasure_concentrated d (n i) (Q i) S hS (hQ i))
      (tupleMeanMeasure_concentrated d (n j) (Q j) S hS (hQ j))) hself

theorem tuple_product_integrable (d n r : ℕ) (x : Fin n → Rd d) (y : Fin r → Rd d)
    (f : Rd d × Rd d → ℝ) :
    Integrable f ((tupleCounting d n x).prod (tupleCounting d r y)) := by
  unfold tupleCounting
  rw [← Measure.sum_fintype, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype,
    integrable_finsetSum_measure]
  intro ij _
  rw [Measure.dirac_prod_dirac]
  exact integrable_dirac enorm_lt_top

/-- The physical energy of the union is the sum over all ordered cell pairs
before averaging. Deterministic site interactions have finite support. -/
theorem cell_log_crossSum_eq (d J : ℕ) (hd : 2 ≤ d) (n : Fin J → ℕ)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) [∀ j, IsFiniteMeasure (Q j)]
    (S : Set (Rd d)) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hQ : ∀ j, ∀ᵐ x ∂Q j, ∀ i, x i ∈ S)
    (hmean : ∀ j, tupleMeanMeasure d (n j) (Q j) ≤ volume)
    (x : (j : Fin J) → Fin (n j) → Rd d) (hx : ∀ j i, x j i ∈ S) :
    finiteDiscrepancyCross d (logKernel d) (cellFamilyCounting d J n x)
      (∑ j, tupleMeanMeasure d (n j) (Q j)) (cellFamilyCounting d J n x)
      (∑ j, tupleMeanMeasure d (n j) (Q j)) = cellFamilyCrossSum d J n Q (logKernel d) x := by
  letI : ∀ j, IsFiniteMeasure (tupleCounting d (n j) (x j)) :=
    fun j => tupleCounting_isFiniteMeasure d (n j) (x j)
  have hμ j : tupleCounting d (n j) (x j) Sᶜ = 0 :=
    (tupleCounting_compl_eq_zero_iff d (n j) (x j) S hS).mpr (hx j)
  have hν j : tupleMeanMeasure d (n j) (Q j) Sᶜ = 0 :=
    tupleMeanMeasure_concentrated d (n j) (Q j) S hS (hQ j)
  have hμν (i j : Fin J) := logKernel_prod_integrable_of_concentrated d hd _ _
    (hmean j) S hbounded (hμ i) (hν j)
  have hνμ (i j : Fin J) : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2)
      ((tupleMeanMeasure d (n i) (Q i)).prod (tupleCounting d (n j) (x j))) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, logKernel,
      norm_sub_rev] using (hμν j i).swap
  unfold cellFamilyCounting cellFamilyCrossSum
  rw [finiteDiscrepancyCross_cellSum d J _ _ _
    (fun i j => tuple_product_integrable d _ _ (x i) (x j) _) hμν hνμ
    (fun i j => logKernel_prod_integrable_of_concentrated d hd _ _
      (hmean j) S hbounded (hν i) (hν j))]
  exact Finset.sum_congr rfl (fun ij _ => finiteDiscrepancyCross_eq_tuple d _ _ _ _ _ _ _
    (tuple_product_integrable d _ _ (x ij.1) (x ij.2) _) (hμν ij.1 ij.2) (hνμ ij.1 ij.2))

/-- A measurable energy on ambient measures, equal to the logarithmic
discrepancy on every configuration of the required mass. -/
def measureEnergy (d m : ℕ) (μ : Measure (Rd d)) : ℝ :=
  Riesz.Analysis.differenceKernelQuadratic (logKernel d) (boundedMeasureKernel d (m^d) μ)
    (volume.restrict (cube d (m : ℝ)))

theorem measureEnergy_measurable (d m : ℕ) : StronglyMeasurable (measureEnergy d m) := by
  letI := cube_background_isFiniteMeasure d m
  exact stronglyMeasurable_boundedQuadratic d (m^d) _ _
    ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm).neg.stronglyMeasurable)

theorem measureEnergy_eq_cross (d m : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasure μ]
    (hmass : μ Set.univ ≤ (m^d : ℕ)) :
    measureEnergy d m μ = finiteDiscrepancyCross d (logKernel d) μ
      (volume.restrict (cube d (m : ℝ))) μ (volume.restrict (cube d (m : ℝ))) := by
  letI := cube_background_isFiniteMeasure d m
  have hb : boundedMeasureKernel d (m^d) μ = μ := if_pos hmass
  rw [measureEnergy, hb, Riesz.Analysis.differenceKernelQuadratic, finiteDiscrepancyCross,
    Riesz.Analysis.integral_symmetric_kernel (logKernel d)
      (fun x y => congrArg (fun r => -Real.log r) (norm_sub_rev x y))
      (volume.restrict (cube d (m : ℝ))) μ]
  ring

theorem measureEnergy_tuple (d m : ℕ) (hd : 2 ≤ d) (x : Fin (m^d) → Rd d)
    (hx : ∀ i, x i ∈ cube d (m : ℝ)) :
    measureEnergy d m (tupleCounting d (m^d) x) = energy d m x := by
  letI := tupleCounting_isFiniteMeasure d (m^d) x
  letI := cube_background_isFiniteMeasure d m
  let V := volume.restrict (cube d (m : ℝ))
  have hV : V (cube d (m : ℝ))ᶜ = 0 := by
    simp only [V, Measure.restrict_apply (measurableSet_cube d (m : ℝ)).compl,
      Set.compl_inter_self, measure_empty]
  have hmix := logKernel_prod_integrable_of_concentrated d hd (tupleCounting d (m^d) x) V
    Measure.restrict_le_self _ (cube_isBounded d (m : ℝ))
    ((tupleCounting_compl_eq_zero_iff d _ x _ (measurableSet_cube d (m : ℝ))).mpr hx) hV
  rw [measureEnergy_eq_cross d m _ (tupleCounting_univ d (m^d) x).le]
  apply finiteDiscrepancyCross_eq_tuple d _ _ _ _ _ _ _
    (tuple_product_integrable d _ _ x x _) hmix
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, logKernel, norm_sub_rev] using hmix.swap

/-- The counting-measure and tuple formulations have the same attainable finite costs. -/
theorem mem_energyValues_of_law (d m : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : BalancedAdmissible d m P) (hi : Integrable (measureEnergy d m) P) :
    (∫ μ, measureEnergy d m μ ∂P) ∈ energyValues d m := by
  obtain ⟨Q,hQ,hmap⟩ := exists_tuple_balanced_law d m P hP
  have hp : MeasurePreserving (tupleCounting d (m^d)) Q P := ⟨measurable_tupleCounting _ _,hmap⟩
  have heq : (measureEnergy d m) ∘ (tupleCounting d (m^d)) =ᵐ[Q] energy d m :=
    hQ.2.1.mono (fun x h => measureEnergy_tuple d m hd x h.2)
  exact ⟨Q,hQ,(hp.integrable_comp_of_integrable hi).congr heq,
    by
    rw [← hmap, integral_map hp.measurable.aemeasurable (measureEnergy_measurable d m).aestronglyMeasurable]
    exact integral_congr_ae heq⟩

def cellSelfCost (d n : ℕ) (Q : Measure (Fin n → Rd d)) (x : Fin n → Rd d) : ℝ :=
  tupleDiscrepancyCross d n n (tupleMeanMeasure d n Q) (tupleMeanMeasure d n Q)
    (logKernel d) (x,x)

/-- An independent assembly of finite-cost cells has a finite cost realized
by a balanced tuple law, equal to the sum of the expected cell costs. -/
theorem sum_cell_cost_mem (d J M : ℕ) (hd : 2 ≤ d) (n : Fin J → ℕ)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) [∀ j, IsProbabilityMeasure (Q j)]
    (hP : BalancedAdmissible d M (cellFamilyCountingLaw d J n Q))
    (hcount : ∑ j, n j = M^d)
    (hQ : ∀ j, ∀ᵐ x ∂Q j, ∀ i, x i ∈ cube d (M : ℝ))
    (hmean : ∀ j, tupleMeanMeasure d (n j) (Q j) ≤ volume)
    (hsum : (∑ j, tupleMeanMeasure d (n j) (Q j)) = volume.restrict (cube d (M : ℝ)))
    (hself : ∀ j, Integrable (cellSelfCost d (n j) (Q j)) (Q j)) :
    (∑ j, ∫ x, cellSelfCost d (n j) (Q j) x ∂Q j) ∈ energyValues d M := by
  let S := cube d (M : ℝ)
  have hc : ∀ i j, Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2)
      ((tupleMeanMeasure d (n i) (Q i)).prod (tupleMeanMeasure d (n j) (Q j))) :=
    fun i j => logKernel_prod_integrable_of_concentrated d hd _ _ (hmean j)
      S (cube_isBounded d _) (tupleMeanMeasure_concentrated d _ _ S (measurableSet_cube d _) (hQ i))
        (tupleMeanMeasure_concentrated d _ _ S (measurableSet_cube d _) (hQ j))
  have hint : Integrable (cellFamilyCrossSum d J n Q (logKernel d)) (Measure.pi Q) :=
    integrable_finsetSum _ (fun ij _ => cellFamily_cross_term_integrable d J n Q _ hc hself ij)
  have hsite : ∀ᵐ x ∂Measure.pi Q, ∀ j i, x j i ∈ S :=
    ae_all_iff.mpr (fun j => ae_of_ae_map (measurable_pi_apply j).aemeasurable
      ((measurePreserving_eval Q j).map_eq.symm ▸ hQ j))
  have heq : (measureEnergy d M) ∘ (cellFamilyCounting d J n) =ᵐ[Measure.pi Q]
      cellFamilyCrossSum d J n Q (logKernel d) := by
    filter_upwards [hsite] with x hx
    letI : ∀ j, IsFiniteMeasure (tupleCounting d (n j) (x j)) :=
      fun j => tupleCounting_isFiniteMeasure d _ _
    letI : IsFiniteMeasure (cellFamilyCounting d J n x) :=
      inferInstanceAs (IsFiniteMeasure (∑ j, tupleCounting d (n j) (x j)))
    rw [Function.comp_apply, measureEnergy_eq_cross d M _ (by rw [cellFamilyCounting_univ,hcount]), ← hsum]
    exact cell_log_crossSum_eq d J hd n Q S (measurableSet_cube d _) (cube_isBounded d _)
      hQ hmean x hx
  have hmi : Integrable (measureEnergy d M) (cellFamilyCountingLaw d J n Q) :=
    (integrable_map_measure (measureEnergy_measurable d M).aestronglyMeasurable
      (measurable_cellFamilyCounting _ _ _).aemeasurable).mpr (hint.congr heq.symm)
  have he : (∫ μ, measureEnergy d M μ ∂cellFamilyCountingLaw d J n Q) =
      ∑ j, ∫ x, cellSelfCost d (n j) (Q j) x ∂Q j := by
    rw [cellFamilyCountingLaw, integral_map (measurable_cellFamilyCounting _ _ _).aemeasurable
      (measureEnergy_measurable d M).aestronglyMeasurable]
    exact (integral_congr_ae heq).trans (cellFamilyCrossSum_expectation d J n Q _ hc hself)
  exact he ▸ mem_energyValues_of_law d M hd _ hP hmi

theorem integral_log_translate_prod (d : ℕ) (u : Rd d)
    (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν] :
    (∫ p : Rd d × Rd d, logKernel d p.1 p.2
      ∂(Measure.map (fun a => u+a) μ).prod (Measure.map (fun a => u+a) ν)) =
      ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂μ.prod ν := by
  rw [Measure.map_prod_map μ ν (measurable_const_add u) (measurable_const_add u)]
  have he : MeasurableEmbedding (Prod.map (fun x : Rd d => u+x) (fun x => u+x)) :=
    ((MeasurableEquiv.addLeft u).prodCongr (MeasurableEquiv.addLeft u)).measurableEmbedding
  simpa only [Prod.map_fst, Prod.map_snd, logKernel, add_sub_add_left_eq_sub] using
    he.integral_map (μ := μ.prod ν) (fun p : Rd d × Rd d => logKernel d p.1 p.2)

theorem log_self_translate (d n : ℕ) (u : Rd d) (Q : Measure (Fin n → Rd d))
    [IsFiniteMeasure Q] (x : Fin n → Rd d) :
    cellSelfCost d n (translateTupleLaw d n u Q) (translateTuple d n u x) =
      cellSelfCost d n Q x := by
  unfold cellSelfCost
  rw [tupleMeanMeasure_translateTupleLaw]
  unfold tupleDiscrepancyCross
  rw [integral_log_translate_prod d u]
  simp only [integral_tupleCounting, translateTuple_apply, (measurableEmbedding_addLeft u).integral_map,
    logKernel, add_sub_add_left_eq_sub]

/-- Translate any attainable finite energy to a prescribed tiling cell. -/
theorem exists_translated_cost (d m : ℕ) (u : Rd d) {r : ℝ} (hr : r ∈ energyValues d m) :
    ∃ Q : Measure (Fin (m^d) → Rd d), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ translatedCube d (m : ℝ) u) ∧
      tupleMeanMeasure d (m^d) Q = volume.restrict (translatedCube d (m : ℝ) u) ∧
      Integrable (cellSelfCost d (m^d) Q) Q ∧
      r = ∫ x, cellSelfCost d (m^d) Q x ∂Q := by
  obtain ⟨Q,hQ,hi,rfl⟩ := hr
  letI : IsProbabilityMeasure Q := hQ.1
  have he : cellSelfCost d (m^d) (translateTupleLaw d (m^d) u Q) ∘ (translateTuple d (m^d) u) =
      energy d m := by
    funext x
    rw [Function.comp_apply, log_self_translate, cellSelfCost, tupleBalanced_tupleMeanMeasure _ _ Q hQ]
    rfl
  refine ⟨_,translateTupleLaw_probability d _ u Q,translateTupleLaw_good _ _ _ _ Q hQ.2.1,
    tupleBalanced_translated_mean d m u Q hQ, ?_, ?_⟩
  · exact ((translateTuple d (m^d) u).measurableEmbedding.integrable_map_iff).mpr (he.symm ▸ hi)
  · rw [translateTupleLaw, integral_map_equiv (translateTuple d (m^d) u)]
    exact congrArg (fun f => ∫ x, f x ∂Q) he.symm

/-- Any finite-cost law for each main and boundary cell can be assembled in
the exact large cube, with no error at cell interfaces. -/
theorem tiling_cost_mem (d M m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (c : (a : CubeTilingIndex d M m) → ℝ)
    (hc : ∀ a, c a ∈ energyValues d (cubeTilingSide d M m a)) :
    (∑ a, c a) ∈ energyValues d M := by
  choose Q hprob hgood hmean hcost he using fun a =>
    exists_translated_cost d (cubeTilingSide d M m a) (cubeTilingOrigin d M m a) (hc a)
  simp_rw [← cubeTilingCell_eq_translatedCube] at hgood hmean
  let e := cubeTilingEquiv d M m
  let n := fun j => cubeTilingSide d M m (e.symm j)^d
  letI : ∀ j, IsProbabilityMeasure (Q (e.symm j)) := fun j => hprob _
  have hm' : (∑ j, tupleMeanMeasure d (n j) (Q (e.symm j))) =
      volume.restrict (cube d (M : ℝ)) :=
    (e.symm.sum_comp (fun a => tupleMeanMeasure d _ (Q a))).trans
      ((Finset.sum_congr rfl (fun a _ => hmean a)).trans (cubeTiling_volume_sum d M m hm))
  have hc' := sum_cell_cost_mem d _ M hd n (fun j => Q (e.symm j))
    (cubeTilingLaw_balanced d M m hm Q hprob hgood hmean)
    ((e.symm.sum_comp (fun a => cubeTilingSide d M m a ^ d)).trans (cubeTiling_point_count d M m hm))
    (fun j => (hgood (e.symm j)).mono (fun _ h i => cubeTilingCell_subset_cube d M m _ (h.2 i)))
    (fun j => by dsimp [n]; rw [hmean]; exact Measure.restrict_le_self) hm' (fun j => hcost _)
  rw [← e.symm.sum_comp c]
  simpa only [he, n] using hc'

theorem main_and_boundary_mem (d M m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    {c v : ℝ} (hc : c ∈ energyValues d m) (hv : v ∈ energyValues d 1) :
    (((M / m)^d : ℕ) * c + ((M^d - ((M / m)*m)^d : ℕ) : ℝ) * v) ∈ energyValues d M := by
  let costs : CubeTilingIndex d M m → ℝ := Sum.elim (fun _ => c) (fun _ => v)
  have h : ∀ a, costs a ∈ energyValues d (cubeTilingSide d M m a) := by
    rintro (a|a)
    · exact hc
    · exact hv
  have hh := tiling_cost_mem d M m hd hm costs h
  change (∑ a : (Fin d → Fin (M/m)) ⊕ CubeRemainderIndex d M m, costs a) ∈ _ at hh
  simpa only [costs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, cubeTiling_remainder_card d M m hm, Nat.cast_pow] using hh

def unitCost (d : ℕ) : ℝ :=
  -(∫ p : Rd d × Rd d, logKernel d p.1 p.2
    ∂(volume.restrict (cube d 1)).prod (volume.restrict (cube d 1)))

theorem unit_cost_of_law (d : ℕ) (hd : 2 ≤ d)
    (Q : Measure (Fin (1^d) → Rd d)) (hQ : TupleBalancedAdmissible d 1 Q) :
    Integrable (energy d 1) Q ∧ (∫ x, energy d 1 x ∂Q) = unitCost d := by
  letI : IsProbabilityMeasure Q := hQ.1
  letI : Subsingleton (Fin (1^d)) := by simp only [one_pow]; infer_instance
  let ν := tupleMeanMeasure d (1^d) Q
  have hV : ν = volume.restrict (cube d 1) := by
    simpa only [Nat.cast_one] using tupleBalanced_tupleMeanMeasure d 1 Q hQ
  have hνS : ν (cube d 1)ᶜ = 0 := by
    simp only [hV, Measure.restrict_apply (measurableSet_cube d 1).compl,
      Set.compl_inter_self, measure_empty]
  have hk := logKernel_prod_integrable_of_concentrated d hd ν ν (hV ▸ Measure.restrict_le_self)
    _ (cube_isBounded d _) hνS hνS
  let B := fun (x : Fin (1^d) → Rd d) => ∑ i, ∫ y, logKernel d (x i) y ∂ν
  let C := fun (x : Fin (1^d) → Rd d) => ∑ i, ∫ y, logKernel d y (x i) ∂ν
  let D := ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂ν.prod ν
  have hB : Integrable B Q := tupleMeanMeasure_integrable_sum d _ Q _ hk.integral_prod_left
  have hC : Integrable C Q := tupleMeanMeasure_integrable_sum d _ Q _ hk.integral_prod_right
  have hD : Integrable (fun _ : Fin (1^d) → Rd d => D) Q := integrable_const _
  have hform : energy d 1 = fun x => -B x - C x + D := by
    funext x
    have hp (ij : Fin (1^d) × Fin (1^d)) : logKernel d (x ij.1) (x ij.2) = 0 := by
      rw [Subsingleton.elim ij.1 ij.2, logKernel_self]
    unfold energy
    simp only [Nat.cast_one, ← hV, ν, tupleDiscrepancyCross_eq_centered, centeredTupleCross, hp,
      Finset.sum_const_zero, zero_sub, B, C, D]
  rw [hform]
  refine ⟨(hB.neg.sub hC).add hD, ?_⟩
  have hBC : Integrable (fun x => -B x - C x) Q := hB.neg.sub hC
  have hneg : Integrable (fun x => -B x) Q := hB.neg
  rw [integral_add hBC hD, integral_sub hneg hC, integral_neg, integral_const]
  have hBi : (∫ x, B x ∂Q) = D :=
    (tupleMeanMeasure_integral_sum d _ Q _ hk.integral_prod_left).trans (integral_prod _ hk).symm
  have hCi : (∫ x, C x ∂Q) = D :=
    (tupleMeanMeasure_integral_sum d _ Q _ hk.integral_prod_right).trans (integral_prod_symm _ hk).symm
  have hunit : unitCost d = -D := by simp only [D, unitCost, hV]
  simp only [hBi, hCi, hunit, probReal_univ, one_smul]
  ring

theorem unitCost_mem (d : ℕ) (hd : 2 ≤ d) : unitCost d ∈ energyValues d 1 := by
  obtain ⟨P,hP⟩ := exists_balanced_law d 1 (by omega) (by decide)
  obtain ⟨Q,hQ,_⟩ := exists_tuple_balanced_law d 1 P hP
  obtain ⟨hi,he⟩ := unit_cost_of_law d hd Q hQ
  exact ⟨Q,hQ,hi,he.symm⟩

theorem unit_tiling_mem (d M : ℕ) (hd : 2 ≤ d) :
    ((M : ℝ)^d * unitCost d) ∈ energyValues d M := by
  simpa using main_and_boundary_mem d M 1 hd (by decide) (unitCost_mem d hd) (unitCost_mem d hd)

/-- On a fixed cube the ordered pair energy is bounded from below by
minus the diameter times the number of ordered pairs. The mixed potentials
are finite and their means equal the background self interaction. -/
theorem energyValues_bddBelow (d m : ℕ) (hd : 2 ≤ d) : BddBelow (energyValues d m) := by
  let S := cube d (m : ℝ)
  let ν := volume.restrict S
  letI : IsFiniteMeasure ν := cube_background_isFiniteMeasure d m
  obtain ⟨L,hL⟩ := Metric.isBounded_iff.mp (cube_isBounded d (m : ℝ))
  let D := ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂ν.prod ν
  let A := ∑ _ij : Fin (m^d) × Fin (m^d), -L
  refine ⟨A-D, ?_⟩
  rintro r ⟨Q,hQ,hi,rfl⟩
  letI : IsProbabilityMeasure Q := hQ.1
  have hV : tupleMeanMeasure d (m^d) Q = ν := tupleBalanced_tupleMeanMeasure d m Q hQ
  have hνS : ν Sᶜ = 0 := by
    simp only [ν, S, Measure.restrict_apply (measurableSet_cube d (m : ℝ)).compl,
      Set.compl_inter_self, measure_empty]
  have hk := logKernel_prod_integrable_of_concentrated d hd ν ν Measure.restrict_le_self
    S (cube_isBounded d _) hνS hνS
  let B := fun (x : Fin (m^d) → Rd d) => ∑ i, ∫ y, logKernel d (x i) y ∂ν
  let C := fun (x : Fin (m^d) → Rd d) => ∑ i, ∫ y, logKernel d y (x i) ∂ν
  have hleft : Integrable (fun a => ∫ y, logKernel d a y ∂ν) (tupleMeanMeasure d (m^d) Q) := by
    rw [hV]; exact hk.integral_prod_left
  have hright : Integrable (fun a => ∫ y, logKernel d y a ∂ν) (tupleMeanMeasure d (m^d) Q) := by
    rw [hV]; exact hk.integral_prod_right
  have hB : Integrable B Q := tupleMeanMeasure_integrable_sum d _ Q _ hleft
  have hC : Integrable C Q := tupleMeanMeasure_integrable_sum d _ Q _ hright
  have hBi : (∫ x, B x ∂Q) = D := by
    dsimp only [B]
    rw [tupleMeanMeasure_integral_sum _ _ _ _ hleft, hV,
      ← integral_prod _ hk]
  have hCi : (∫ x, C x ∂Q) = D := by
    dsimp only [C]
    rw [tupleMeanMeasure_integral_sum _ _ _ _ hright, hV,
      ← integral_prod_symm _ hk]
  have hAB : Integrable (fun x => A - B x) Q := (integrable_const A).sub hB
  have hABC : Integrable (fun x => A - B x - C x) Q := hAB.sub hC
  have hint : Integrable (fun x => A - B x - C x + D) Q := hABC.add (integrable_const D)
  have he : (∫ x, A - B x - C x + D ∂Q) = A-D := by
    rw [integral_add hABC (integrable_const D), integral_sub hAB hC,
        integral_sub (integrable_const A) hB, integral_const, integral_const, hBi, hCi]
    simp only [probReal_univ, one_smul]
    ring
  rw [← he]
  apply integral_mono_ae hint hi
  filter_upwards [hQ.2.1] with x hx
  have hp : A ≤ ∑ ij : Fin (m^d) × Fin (m^d), logKernel d (x ij.1) (x ij.2) :=
    Finset.sum_le_sum (fun (ij : Fin (m^d) × Fin (m^d)) _ => neg_le_neg
      ((Real.log_le_self (norm_nonneg (x ij.1 - x ij.2))).trans
        (dist_eq_norm (x ij.1) (x ij.2) ▸ hL (hx.2 ij.1) (hx.2 ij.2))))
  change A - B x - C x + D ≤ tupleDiscrepancyCross _ _ _ ν ν _ (x,x)
  rw [← hV, tupleDiscrepancyCross_eq_centered, centeredTupleCross, hV]
  exact add_le_add (sub_le_sub_right (sub_le_sub_right hp (B x)) (C x)) le_rfl

theorem bLog_one (d : ℕ) (hd : 2 ≤ d) : bLog d 1 = unitCost d := by
  have hu := unitCost_mem d hd
  apply le_antisymm (csInf_le (energyValues_bddBelow d 1 hd) hu)
  refine le_csInf ⟨_,hu⟩ ?_
  rintro _ ⟨Q,hQ,_,rfl⟩
  exact (unit_cost_of_law d hd Q hQ).2.symm.le

theorem bLog_le_unit (d M : ℕ) (hd : 2 ≤ d) : bLog d M ≤ (M : ℝ)^d * unitCost d :=
  csInf_le (energyValues_bddBelow d M hd) (unit_tiling_mem d M hd)

theorem bLog_tiling (d M m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) :
    bLog d M ≤ ((M / m)^d : ℕ) * bLog d m +
      ((M^d - ((M / m)*m)^d : ℕ) : ℝ) * bLog d 1 := by
  rw [bLog_one d hd]
  apply le_of_forall_pos_le_add
  intro ε hε
  let k : ℝ := ((M / m)^d : ℕ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hkp : 0 < k+1 := by positivity
  have htol : 0 < ε / (k+1) := div_pos hε hkp
  have hn : (energyValues d m).Nonempty := ⟨_,unit_tiling_mem d m hd⟩
  have hnear : sInf (energyValues d m) < bLog d m + ε / (k+1) := lt_add_of_pos_right _ htol
  obtain ⟨r,hr,hrε⟩ := (csInf_lt_iff (energyValues_bddBelow d m hd) hn).mp hnear
  have htile := csInf_le (energyValues_bddBelow d M hd)
    (main_and_boundary_mem d M m hd hm hr (unitCost_mem d hd))
  change bLog d M ≤ k*r + _ at htile
  change bLog d M ≤ k*bLog d m + _ + ε
  have h1 := mul_le_mul_of_nonneg_left hrε.le hk
  nlinarith only [htile, h1, div_mul_cancel₀ ε hkp.ne', htol]

/-- A uniform lower bound on the attainable expected energy per unit volume
is the remaining stability input to the finite-volume thermodynamic limit. -/
theorem density_limit_of_stability (d : ℕ) (hd : 2 ≤ d) {a : ℝ}
    (hstab : ∀ m : ℕ, 0 < m → ∀ r ∈ energyValues d m, a * (m : ℝ)^d ≤ r) :
    Tendsto (fun M : ℕ => bLog d M / (M : ℝ)^d) atTop (𝓝 (bStar d)) := by
  apply density_tendsto d (bLog d) _ (fun M m => bLog_tiling d M m hd)
  refine ⟨a,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) d)).mpr
  exact le_csInf ⟨_,unit_tiling_mem d m hd⟩ (hstab m hm)



end SphericalRiesz.LogCube
