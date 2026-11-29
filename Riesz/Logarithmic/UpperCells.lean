import Riesz.Logarithmic.Upper
import Riesz.Logarithmic.Cube
import Riesz.Negative.SphericalAssembly

/-! Transfer logarithmic cube energies to a chart, with all source
  integrability conditions obtained from the bounded cube and its volume measure. -/
noncomputable section
open MeasureTheory Set RieszShowcase Riesz.Negative
namespace SphericalRiesz.LogTransport

theorem kernel_eq_cube (d : ℕ) (p : Rd d × Rd d) :
    kernel p = LogCube.logKernel d p.1 p.2 := by
  simp only [kernel, LogCube.logKernel, dist_eq_norm]

theorem kernel_counting_integrable (d n : ℕ) (x : Fin n → Rd d) :
    Integrable kernel ((tupleCounting d n x).prod (tupleCounting d n x)) := by
  rw [tupleCounting, ← Measure.sum_fintype, Measure.prod_sum, Measure.sum_fintype]
  apply integrable_finsetSum_measure.mpr
  intro i _
  rw [Measure.dirac_prod_dirac]
  exact integrable_dirac enorm_lt_top

/-- Identifies the positive-measure expansion with the existing tuple discrepancy. -/
theorem tuple_cross_eq_centered (d n : ℕ) (x : Fin n → Rd d) (ν : Measure (Rd d))
    [IsFiniteMeasure ν] (hmix : Integrable kernel ((tupleCounting d n x).prod ν)) :
    tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x) =
      @centered _ _ _ (tupleCounting d n x) ν (tupleCounting_isFiniteMeasure d n x) _ := by
  letI := tupleCounting_isFiniteMeasure d n x
  have hflip (a b : Rd d) : LogCube.logKernel d a b = LogCube.logKernel d b a := by
    simp only [LogCube.logKernel, norm_sub_rev a b]
  unfold tupleDiscrepancyCross centered
  rw [integral_prod _ (kernel_counting_integrable d n x), integral_prod _ hmix]
  simp only [kernel_eq_cube]
  have hmixflip : (∫ b, ∫ a, LogCube.logKernel d a b ∂ν ∂tupleCounting d n x) =
      ∫ b, ∫ a, LogCube.logKernel d b a ∂ν ∂tupleCounting d n x := by
    conv_lhs => enter [2, b, 2, a]; rw [hflip a b]
  rw [hmixflip]
  ring


/-- The chart error for an actual tuple against a diffuse bounded-volume
background of the same mass. It holds for every admissible placement. -/
theorem tuple_chart_error (d a n : ℕ) (hd : 2 ≤ d) (S : Set (Rd d))
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (T : Rd d → Rd a) (hT : Measurable T) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hchart : ∀ x ∈ S, ∀ y ∈ S,
      (1 - δ) * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ (1 + δ) * dist x y)
    (x : Fin n → Rd d) (hx : ∀ i, x i ∈ S)
    (ν : Measure (Rd d)) [IsFiniteMeasure ν] (hν : ν Sᶜ = 0)
    (hvol : ν ≤ volume) (hm : ν univ = n) :
    |tupleDiscrepancyCross a n n (ν.map T) (ν.map T) (LogCube.logKernel a)
        (fun i => T (x i), fun i => T (x i)) -
      tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x)| ≤
      8 * δ * (n : ℝ) ^ 2 := by
  let μ := tupleCounting d n x
  letI := tupleCounting_isFiniteMeasure d n x
  have hμ : μ Sᶜ = 0 := (tupleCounting_compl_eq_zero_iff d n x S hS).mpr hx
  have hker : (kernel : Rd d × Rd d → ℝ) = fun p => LogCube.logKernel d p.1 p.2 :=
    funext (kernel_eq_cube d)
  have hmix : Integrable kernel (μ.prod ν) := by
    simpa only [hker] using
      LogCube.logKernel_prod_integrable_of_concentrated d hd μ ν hvol S hb hμ hν
  have hbg : Integrable kernel (ν.prod ν) := by
    simpa only [hker] using
      LogCube.logKernel_prod_integrable_of_concentrated d hd ν ν hvol S hb hν hν
  have hmt := (pair_transport T hT S δ hδ hδ' hchart μ ν hμ hν hmix).1
  have herr := centered_transport T hT S δ hδ hδ' hchart μ ν hμ hν n
    (tupleCounting_univ d n x) hm (kernel_counting_integrable d n x) hmix hbg
  have hpush : μ.map T = tupleCounting a n (fun i => T (x i)) :=
    Riesz.Configuration.tupleCounting_map_measurable d a n T hT x
  rw [hpush] at hmt
  simpa only [tuple_cross_eq_centered _ _ _ _ hmt, tuple_cross_eq_centered _ _ _ _ hmix,
    hpush] using herr


theorem measurable_tuple_energy (d n : ℕ) (ν : Measure (Rd d)) [IsFiniteMeasure ν] :
    Measurable (fun x : Fin n → Rd d =>
      tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x)) := by
  have hk : Measurable (fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2) :=
    Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm |>.neg
  have hright := hk.stronglyMeasurable.integral_prod_right' (ν := ν)
  have hleft := hk.stronglyMeasurable.integral_prod_left' (μ := ν)
  simp only [tupleDiscrepancyCross, integral_tupleCounting]
  exact (((Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    hk.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))))).sub
      (Finset.measurable_sum _ (fun i _ => hright.measurable.comp (measurable_pi_apply i)))).sub
      (Finset.measurable_sum _ (fun j _ => hleft.measurable.comp (measurable_pi_apply j)))).add
      measurable_const

/-- Expected self-energy of the pushed-forward tuple law in a chart. The result
supplies integrability on the target as well as the sharp order in the cell mass. -/
theorem law_chart_error (d a n : ℕ) (hd : 2 ≤ d) (S : Set (Rd d))
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    (T : Rd d → Rd a) (hT : Measurable T) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hchart : ∀ x ∈ S, ∀ y ∈ S,
      (1 - δ) * dist x y ≤ dist (T x) (T y) ∧ dist (T x) (T y) ≤ (1 + δ) * dist x y)
    (ν : Measure (Rd d)) [IsFiniteMeasure ν] (hν : ν Sᶜ = 0)
    (hvol : ν ≤ volume) (hm : ν univ = n)
    (Q : Measure (Fin n → Rd d)) [IsProbabilityMeasure Q] (hQ : ∀ᵐ x ∂Q, ∀ i, x i ∈ S)
    (hi : Integrable (fun x => tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x)) Q) :
    let R := Q.map (negativeTransportTuple d a n T)
    let E := fun y => tupleDiscrepancyCross a n n (ν.map T) (ν.map T) (LogCube.logKernel a) (y,y)
    Integrable E R ∧ |(∫ y, E y ∂R) -
      ∫ x, tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x) ∂Q| ≤ 8*δ*(n:ℝ)^2 := by
  dsimp only
  let f := fun x : Fin n → Rd d =>
    tupleDiscrepancyCross a n n (ν.map T) (ν.map T) (LogCube.logKernel a)
      (negativeTransportTuple d a n T x, negativeTransportTuple d a n T x)
  let g := fun x : Fin n → Rd d => tupleDiscrepancyCross d n n ν ν (LogCube.logKernel d) (x,x)
  have ht := measurable_negativeTransportTuple d a n T hT
  have he := measurable_tuple_energy a n (ν.map T)
  have hbnd : ∀ᵐ x ∂Q, ‖f x - g x‖ ≤ 8 * δ * (n : ℝ)^2 := hQ.mono (fun x hx => by
    rw [Real.norm_eq_abs]
    exact tuple_chart_error d a n hd S hS hb T hT δ hδ hδ' hchart x hx ν hν hvol hm)
  have hfi : Integrable f Q := by
    apply integrable_of_norm_sub_le (he.comp ht).aestronglyMeasurable hi
      (integrable_const (8 * δ * (n : ℝ)^2))
    change ∀ᵐ x ∂Q, ‖g x - f x‖ ≤ _
    exact hbnd.mono (fun x hx => (norm_sub_rev (g x) (f x)).le.trans hx)
  refine ⟨(integrable_map_measure he.aestronglyMeasurable ht.aemeasurable).2 hfi, ?_⟩
  rw [integral_map ht.aemeasurable he.aestronglyMeasurable]
  have her := norm_integral_le_of_norm_le_const hbnd
  rw [integral_sub hfi hi, Real.norm_eq_abs, probReal_univ, mul_one] at her
  exact her


open Riesz.Geometry Riesz.Stationary Riesz.Asymptotics Riesz.Configuration

/-- An area-preserving spherical chart produces a balanced law on its physical
cell, with the logarithmic expected-energy budget from the cube law. -/
theorem physical_cell (d m N : ℕ) (hd : 2 ≤ d) (hm : 0 < m) (δ R : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hR : 0 < R) (hRN : R^d * omega d = N)
    (D : Set (Rd d)) (F : Rd d → Sphere d) (hD : MeasurableSet D)
    (hF : ContinuousOn F D) (hFi : Set.InjOn F D)
    (harea : ∀ E, MeasurableSet E → E ⊆ D → sphericalMeasure d (F '' E) =
      (ENNReal.ofReal (omega d))⁻¹ * (volume : Measure (Rd d)) E)
    (z : GridIndex d) (hcell : latticeCell d ((m:ℝ)/R) 0 z ⊆ D)
    (hmetric : ∀ x ∈ D, ∀ y ∈ D,
      (1-δ)*‖x-y‖ ≤ chord d (F x) (F y) ∧ chord d (F x) (F y) ≤ (1+δ)*‖x-y‖)
    (Q : Measure (Fin (m^d) → Rd d)) (hQ : TupleBalancedAdmissible d m Q)
    (hi : Integrable (LogCube.energy d m) Q) :
    let C := F '' latticeCell d ((m:ℝ)/R) 0 z
    let T := negativePhysicalCellMap d m R D F z
    let QT := Q.map (negativeTransportTuple d (d+1) (m^d) T)
    let ν : Measure (Rd (d+1)) := residualPhysicalBackground d R C
    let E := fun y => tupleDiscrepancyCross (d+1) (m^d) (m^d) ν ν (LogCube.logKernel (d+1)) (y,y)
    IsProbabilityMeasure QT ∧ (∀ᵐ x ∂QT, Function.Injective x ∧
      ∀ i, x i ∈ (fun y : Sphere d => R • y.val) '' C) ∧
      tupleMeanMeasure (d+1) (m^d) QT = ν ∧ Integrable E QT ∧
      (∫ y, E y ∂QT) ≤ (∫ x, LogCube.energy d m x ∂Q) + 8 * δ * ((m^d : ℕ) : ℝ)^2 := by
  dsimp only
  let T := negativePhysicalCellMap d m R D F z
  let B := cube d (m : ℝ)
  letI := cube_background_isFiniteMeasure d m
  letI : IsProbabilityMeasure Q := hQ.1
  have hT := measurable_negativePhysicalCellMap d m R D F hD hF z
  have hmet : ∀ x ∈ B, ∀ y ∈ B, (1-δ)*dist x y ≤ dist (T x) (T y) ∧
      dist (T x) (T y) ≤ (1+δ)*dist x y := by
    intro x hx y hy
    simpa only [T, dist_eq_norm, negativePhysicalCellMap, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR] using
      sphericalCellMap_relative_distance d (m:ℝ) R δ hR z D F hcell hmetric y hy x hx
  have hν : (volume.restrict B) Bᶜ = 0 := by simp [B, Measure.restrict_apply (measurableSet_cube d _).compl]
  have hc := law_chart_error d (d+1) (m^d) hd B (measurableSet_cube d _) (cube_isBounded d _)
    T hT δ hδ hδ' hmet (volume.restrict B) hν Measure.restrict_le_self (cube_background_mass d m)
    Q (hQ.2.1.mono (fun x hx => hx.2)) hi
  have hg := negativePhysicalCellTuple_certificate d m N 1 δ R hm (by norm_num) (by norm_num)
    hδ hδ' hR hRN D F hD hF hFi harea z hcell hmetric Q hQ
  have hmap := hg.2.2.1
  rw [tupleMeanMeasure_negativeTransportTuple _ _ _ _ hT, tupleBalanced_tupleMeanMeasure d m Q hQ] at hmap
  dsimp only [B, T] at hc
  rw [hmap] at hc
  exact ⟨hg.1, hg.2.1, hg.2.2.1, hc.1, sub_le_iff_le_add'.mp (abs_le.mp hc.2).2⟩

end SphericalRiesz.LogTransport
