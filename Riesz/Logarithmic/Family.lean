import Riesz.Logarithmic.UpperCells
import Mathlib.Algebra.BigOperators.Fin

/-! Exact-count assembly of independent finite logarithmic cells. -/
noncomputable section
open MeasureTheory Set Filter RieszShowcase Riesz.Negative
open scoped ENNReal
namespace SphericalRiesz.LogTransport

/-- Flatten the labeled cell family to a tuple retaining every point. -/
def flatten (d J : ℕ) (n : Fin J → ℕ)
    (x : (j : Fin J) → Fin (n j) → Rd d) (a : Fin (∑ j, n j)) : Rd d :=
  cellFamilySites d J n x (finSigmaFinEquiv.symm a)

theorem measurable_flatten (d J : ℕ) (n : Fin J → ℕ) : Measurable (flatten d J n) :=
  measurable_pi_lambda _ (fun i =>
    (measurable_pi_apply (finSigmaFinEquiv.symm i).2).comp
      (measurable_pi_apply (finSigmaFinEquiv.symm i).1))

theorem flatten_counting (d J : ℕ) (n : Fin J → ℕ) (x : (j : Fin J) → Fin (n j) → Rd d) :
    tupleCounting d (∑ j, n j) (flatten d J n x) = cellFamilyCounting d J n x := by
  simpa only [tupleCounting, flatten, cellFamilyCounting, Fintype.sum_sigma, cellFamilySites] using
    (Equiv.sum_comp finSigmaFinEquiv.symm (fun i => Measure.dirac (cellFamilySites d J n x i)))

theorem flatten_law_mean (d J : ℕ) (n : Fin J → ℕ)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) [∀ j, IsProbabilityMeasure (Q j)] :
    tupleMeanMeasure d (∑ j, n j) ((Measure.pi Q).map (flatten d J n)) =
      ∑ j, tupleMeanMeasure d (n j) (Q j) := by
  ext D hD
  rw [tupleMeanMeasure_apply _ _ _ _ hD]
  have hmeas : Measurable (fun x : Fin (∑ j, n j) → Rd d => tupleCounting d _ x D) :=
    (Measure.measurable_coe hD).comp (measurable_tupleCounting _ _)
  rw [lintegral_map hmeas (measurable_flatten d J n)]
  simp_rw [flatten_counting]
  rw [← lintegral_map (Measure.measurable_coe hD) (measurable_cellFamilyCounting d J n)]
  exact cellFamilyCountingLaw_mean d J n Q D hD


private theorem pair_kernel_measurable (d : ℕ) : Measurable (fun p : Rd d × Rd d =>
    LogCube.logKernel d p.1 p.2) := by
  exact Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm |>.neg

theorem integrable_counting_cross (d n m : ℕ) (x : Fin n → Rd d) (y : Fin m → Rd d) :
    Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2)
      ((tupleCounting d n x).prod (tupleCounting d m y)) := by
  simp only [tupleCounting, ← Measure.sum_fintype, Measure.prod_sum]
  rw [Measure.sum_fintype]
  apply integrable_finsetSum_measure.mpr
  intro i _
  rw [Measure.dirac_prod_dirac]
  exact integrable_dirac enorm_lt_top

theorem integrable_counting_background (d n : ℕ) (x : Fin n → Rd d)
    (ν : Measure (Rd d)) [IsFiniteMeasure ν]
    (h : ∀ i, Integrable (LogCube.logKernel d (x i)) ν) :
    Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2)
      ((tupleCounting d n x).prod ν) := by
  rw [tupleCounting, ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype]
  apply integrable_finsetSum_measure.mpr
  intro i _
  rw [Measure.dirac_prod]
  exact (integrable_map_measure (pair_kernel_measurable d).aestronglyMeasurable
    measurable_prodMk_left.aemeasurable).mpr (h i)

theorem integrable_swap_log (d : ℕ) (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν]
    (h : Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (μ.prod ν)) :
    Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (ν.prod μ) := by
  exact h.swap.congr (Eventually.of_forall (fun p => by
    change -Real.log ‖p.2-p.1‖ = -Real.log ‖p.1-p.2‖
    rw [norm_sub_rev p.2 p.1]))


/-- Exact finite additivity of the realized discrepancy before taking expectations. -/
theorem flatten_energy (d J : ℕ) (n : Fin J → ℕ)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) [∀ j, IsProbabilityMeasure (Q j)]
    (ν : Measure (Rd d)) [IsFiniteMeasure ν] (hmean : ∑ j, tupleMeanMeasure d (n j) (Q j) = ν)
    (hk : Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (ν.prod ν))
    (x : (j : Fin J) → Fin (n j) → Rd d)
    (hs : ∀ j i, Integrable (LogCube.logKernel d (x j i)) ν) :
    tupleDiscrepancyCross d _ _ ν ν (LogCube.logKernel d)
        (flatten d J n x, flatten d J n x) = cellFamilyCrossSum d J n Q (LogCube.logKernel d) x := by
  let y := flatten d J n x
  let μ := fun j => tupleCounting d (n j) (x j)
  let β := fun j => tupleMeanMeasure d (n j) (Q j)
  letI : ∀ j, IsFiniteMeasure (μ j) := fun j => tupleCounting_isFiniteMeasure _ _ _
  letI := tupleCounting_isFiniteMeasure d _ y
  have hb (j : Fin J) : β j ≤ ν := by
    rw [← hmean]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)
  have hμb (i j : Fin J) := integrable_counting_background d _ (x i) (β j)
    (fun k => (hs i k).mono_measure (hb j))
  have hwhole := integrable_counting_background d _ y ν (fun i =>
    hs (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2)
  rw [← finiteDiscrepancyCross_eq_tuple d _ _ _ y y ν ν (integrable_counting_cross d _ _ y y)
    hwhole (integrable_swap_log d _ _ hwhole)]
  change finiteDiscrepancyCross d _ (tupleCounting d _ (flatten d J n x)) ν
    (tupleCounting d _ (flatten d J n x)) ν = _
  rw [flatten_counting, ← hmean]
  change finiteDiscrepancyCross d _ (∑ j, μ j) (∑ j, β j) (∑ j, μ j) (∑ j, β j) = _
  rw [finiteDiscrepancyCross_cellSum d J (LogCube.logKernel d) μ β
    (fun i j => integrable_counting_cross d _ _ (x i) (x j)) hμb
    (fun i j => integrable_swap_log d _ _ (hμb j i))
    (fun i j => hk.mono_measure (Measure.prod_mono (hb i) (hb j)))]
  exact Finset.sum_congr rfl (fun ij _ => finiteDiscrepancyCross_eq_tuple d _ _ _
    (x ij.1) (x ij.2) _ _ (integrable_counting_cross d _ _ _ _) (hμb ij.1 ij.2)
    (integrable_swap_log d _ _ (hμb ij.2 ij.1)))


/-- Independent exact-count assembly at finite mass. Off-diagonal cell terms
cancel after pushforward to the single labeled tuple. -/
theorem assemble_laws (d J N : ℕ) (n : Fin J → ℕ) (hn : ∑ j, n j = N)
    (Q : (j : Fin J) → Measure (Fin (n j) → Rd d)) (hp : ∀ j, IsProbabilityMeasure (Q j))
    (B : Fin J → Set (Rd d)) (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (S : Set (Rd d)) (hsub : ∀ j, B j ⊆ S)
    (hg : ∀ j, ∀ᵐ x ∂Q j, Function.Injective x ∧ ∀ i, x i ∈ B j)
    (ν : Measure (Rd d)) [IsFiniteMeasure ν] (hmean : ∑ j, tupleMeanMeasure d (n j) (Q j) = ν)
    (hk : Integrable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) (ν.prod ν))
    (hs : ∀ z ∈ S, Integrable (LogCube.logKernel d z) ν)
    (hself : ∀ j, Integrable (fun x => tupleDiscrepancyCross d (n j) (n j)
      (tupleMeanMeasure d (n j) (Q j)) (tupleMeanMeasure d (n j) (Q j))
      (LogCube.logKernel d) (x,x)) (Q j))
    (hSm : MeasurableSet S) :
    ∃ P : Measure (Fin N → Rd d), IsProbabilityMeasure P ∧
      (∀ᵐ y ∂P, Function.Injective y ∧ ∀ i, y i ∈ S) ∧
      tupleMeanMeasure d N P = ν ∧
      Integrable (fun y => tupleDiscrepancyCross d N N ν ν (LogCube.logKernel d) (y,y)) P ∧
      (∫ y, tupleDiscrepancyCross d N N ν ν (LogCube.logKernel d) (y,y) ∂P) =
        ∑ j, ∫ x, tupleDiscrepancyCross d (n j) (n j) (tupleMeanMeasure d (n j) (Q j))
          (tupleMeanMeasure d (n j) (Q j)) (LogCube.logKernel d) (x,x) ∂Q j := by
  subst N
  letI : ∀ j, IsProbabilityMeasure (Q j) := hp
  let P := (Measure.pi Q).map (flatten d J n)
  have hfl := measurable_flatten d J n
  have hj := cellFamily_joint_good d J n Q B hg
  have hgm : MeasurableSet {y : Fin (∑ j, n j) → Rd d | Function.Injective y ∧ ∀ i, y i ∈ S} :=
    (measurableSet_injective_tuples _ _).inter (by
      change MeasurableSet {y : Fin (∑ j, n j) → Rd d | ∀ i, y i ∈ S}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter (fun i => hSm.preimage (measurable_pi_apply i)))
  have hgood : ∀ᵐ y ∂P, Function.Injective y ∧ ∀ i, y i ∈ S := by
    apply (ae_map_iff hfl.aemeasurable hgm).mpr
    filter_upwards [hj] with x hx
    exact ⟨(cellFamilySites_injective d J n x B hdis hx).comp finSigmaFinEquiv.symm.injective,
      fun i => hsub _ ((hx (finSigmaFinEquiv.symm i).1).2 (finSigmaFinEquiv.symm i).2)⟩
  have hcost := measurable_tuple_energy d (∑ j, n j) ν
  have heq : ∀ᵐ x ∂Measure.pi Q, tupleDiscrepancyCross d _ _ ν ν (LogCube.logKernel d)
      (flatten d J n x, flatten d J n x) = cellFamilyCrossSum d J n Q (LogCube.logKernel d) x :=
    hj.mono (fun x hx => flatten_energy d J n Q ν hmean hk x
      (fun j i => hs _ (hsub j ((hx j).2 i))))
  have hbj (j : Fin J) : tupleMeanMeasure d (n j) (Q j) ≤ ν := by
    rw [← hmean]
    exact Finset.single_le_sum (fun k _ => (show (0 : Measure (Rd d)) ≤ tupleMeanMeasure d (n k) (Q k) from bot_le)) (Finset.mem_univ j)
  have hh := fun i j => hk.mono_measure (Measure.prod_mono (hbj i) (hbj j))
  have hi : Integrable (cellFamilyCrossSum d J n Q (LogCube.logKernel d)) (Measure.pi Q) :=
    integrable_finsetSum _ (fun ij _ => cellFamily_cross_term_integrable d J n Q _ hh hself ij)
  refine ⟨P, Measure.isProbabilityMeasure_map hfl.aemeasurable, hgood,
    (flatten_law_mean d J n Q).trans hmean, ?_, ?_⟩
  · exact (integrable_map_measure hcost.aestronglyMeasurable hfl.aemeasurable).mpr (hi.congr (heq.mono (fun _ hx => hx.symm)))
  · rw [show P = (Measure.pi Q).map (flatten d J n) from rfl,
      integral_map hfl.aemeasurable hcost.aestronglyMeasurable, integral_congr_ae heq]
    exact cellFamilyCrossSum_expectation d J n Q _ hh hself

end SphericalRiesz.LogTransport
