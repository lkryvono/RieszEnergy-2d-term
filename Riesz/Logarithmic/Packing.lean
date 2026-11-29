import Riesz.Logarithmic.Family
import Riesz.Logarithmic.SpherePair
import Riesz.Logarithmic.PhysicalTuple
import Riesz.Logarithmic.Filling
import Riesz.Logarithmic.CubeLimit
import Riesz.Negative.SphericalAssembly

/-! Spherical packing with logarithmic cube costs and a boundary law. -/
noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Negative Riesz.Configuration Riesz.Stationary Riesz.Geometry Riesz.Asymptotics
open scoped ENNReal Topology
namespace SphericalRiesz.LogTransport

def cellCost (a n : ℕ) (ν : Measure (Rd a)) (x : Fin n → Rd a) : ℝ :=
  tupleDiscrepancyCross a n n ν ν (LogCube.logKernel a) (x,x)

/-- A boundary budget for a radius and a total mass. The slope is paid only
on the missing cells, and the overhead contributes to the final density. -/
def BoundaryBudget (d N : ℕ) (R slope overhead : ℝ) : Prop :=
  ∀ U : Set (RieszShowcase.Sphere d), MeasurableSet U → ∀ M : ℕ,
    (residualPhysicalBackground d R U : Measure (Rd (d+1))) Set.univ = M →
    ∃ Q : Measure (Fin M → Rd (d+1)), IsProbabilityMeasure Q ∧
      (∀ᵐ x ∂Q, Function.Injective x ∧ ∀ i, x i ∈ (fun y : RieszShowcase.Sphere d => R • y.val) '' U) ∧
      tupleMeanMeasure (d+1) M Q = (residualPhysicalBackground d R U : Measure (Rd (d+1))) ∧
      Integrable (cellCost (d+1) M (residualPhysicalBackground d R U)) Q ∧
      (∫ x, cellCost (d+1) M (residualPhysicalBackground d R U) x ∂Q) ≤ slope * M + overhead * N

theorem spherical_tuple_of_cells (d m N J : ℕ) (hd : 2 ≤ d)
    (δ R eta slope overhead : ℝ) (hm : 0 < m) (hN : 0 < N)
    (hδ0 : 0 ≤ δ) (hδh : δ ≤ 1 / 2) (hR : 0 < R) (hRN : R ^ d * omega d = N)
    (hsl : 0 ≤ slope) (hrb : BoundaryBudget d N R slope overhead)
    (D : Fin J → Set (Rd d)) (F : Fin J → Rd d → RieszShowcase.Sphere d) (z : Fin J → GridIndex d)
    (hD : ∀ j, MeasurableSet (D j)) (hF : ∀ j, ContinuousOn (F j) (D j))
    (hFi : ∀ j, Set.InjOn (F j) (D j))
    (harea : ∀ j E, MeasurableSet E → E ⊆ D j → sphericalMeasure d (F j '' E) =
      (ENNReal.ofReal (omega d))⁻¹ * (volume : Measure (Rd d)) E)
    (hcell : ∀ j, latticeCell d ((m : ℝ) / R) 0 (z j) ⊆ D j)
    (hmetric : ∀ j, ∀ x ∈ D j, ∀ y ∈ D j,
      (1 - δ) * ‖x - y‖ ≤ chord d (F j x) (F j y) ∧
        chord d (F j x) (F j y) ≤ (1 + δ) * ‖x - y‖)
    (hdisjoint : Pairwise (fun i j => Disjoint
      (F i '' latticeCell d ((m : ℝ) / R) 0 (z i))
      (F j '' latticeCell d ((m : ℝ) / R) 0 (z j))))
    (hmiss : sphericalMeasure d (⋃ j, F j '' latticeCell d ((m : ℝ) / R) 0 (z j))ᶜ < ENNReal.ofReal eta)
    (Q : Measure (Fin (m ^ d) → Rd d)) (hQ : TupleBalancedAdmissible d m Q)
    (hi : Integrable (LogCube.energy d m) Q) :
    ∃ QT : Measure (Fin N → Rd (d + 1)), IsProbabilityMeasure QT ∧
      (∀ᵐ x ∂QT, Function.Injective x ∧ ∀ i, ‖x i‖ = R) ∧
      tupleMeanMeasure (d+1) N QT = (negativeSphericalBackground d R : Measure (Rd (d+1))) ∧
      Integrable (cellCost (d+1) N (negativeSphericalBackground d R)) QT ∧
      (∫ x, cellCost (d+1) N (negativeSphericalBackground d R) x ∂QT) / N ≤
        (∫ x, LogCube.energy d m x ∂Q) / (m:ℝ)^d + 8*δ*(m:ℝ)^d +
        (|(∫ x, LogCube.energy d m x ∂Q) / (m:ℝ)^d| + slope)*eta + overhead := by
  let C : Fin J → Set (RieszShowcase.Sphere d) := fun j => F j '' latticeCell d ((m : ℝ) / R) 0 (z j)
  let U : Set (RieszShowcase.Sphere d) := (⋃ j, C j)ᶜ
  let ν : Fin J → FiniteMeasure (Rd (d + 1)) := fun j => residualPhysicalBackground d R (C j)
  let Qmain := fun j : Fin J => Q.map (negativeTransportTuple d (d + 1) (m ^ d)
    (negativePhysicalCellMap d m R (D j) (F j) (z j)))
  have hC (j : Fin J) : MeasurableSet (C j) :=
    (latticeCell_measurable d _ 0 _).image_of_continuousOn_injOn
      ((hF j).mono (hcell j)) ((hFi j).mono (hcell j))
  have hU : MeasurableSet U := (MeasurableSet.iUnion hC).compl
  have hmain (j : Fin J) := physical_cell d m N hd hm δ R hδ0 hδh hR hRN (D j) (F j) (hD j) (hF j) (hFi j) (harea j) (z j) (hcell j) (hmetric j) Q hQ hi
  letI : ∀ j, IsProbabilityMeasure (Qmain j) := fun j => (hmain j).1
  have hνmass (j : Fin J) : (ν j : Measure (Rd (d + 1))) Set.univ = (m ^ d : ℕ) :=
    ((congrArg (fun μ : Measure (Rd (d + 1)) => μ Set.univ) (hmain j).2.2.1).symm).trans
      (tupleMeanMeasure_univ_eq_count (d + 1) (m ^ d) (Qmain j))
  have hpart := residualPhysicalBackground_partition d J R C hC hdisjoint
  have hcountmass : ((J * m ^ d : ℕ) : ℝ≥0∞) +
      (residualPhysicalBackground d R U : Measure (Rd (d + 1))) Set.univ = N := by
    calc
      _ = ((∑ j, (ν j : Measure (Rd (d + 1)))) +
          (residualPhysicalBackground d R U : Measure (Rd (d + 1)))) Set.univ := by
        simp only [Measure.add_apply, Measure.finsetSum_apply, hνmass,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      _ = (negativeSphericalBackground d R : Measure (Rd (d + 1))) Set.univ :=
        congrArg (fun μ : Measure (Rd (d + 1)) => μ Set.univ) hpart
      _ = N := negativeSphericalBackground_mass d N R hRN
  have hreal := congrArg ENNReal.toReal hcountmass
  rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  have hpacking : J * m ^ d ≤ N := by
    exact_mod_cast (show ((J * m ^ d : ℕ) : ℝ) ≤ (N : ℝ) by
      nlinarith only [hreal, ENNReal.toReal_nonneg
        (a := (residualPhysicalBackground d R U : Measure (Rd (d + 1))) Set.univ)])
  let M := N - J * m ^ d
  have hM : (residualPhysicalBackground d R U : Measure (Rd (d + 1))) Set.univ = M := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
    rw [ENNReal.toReal_natCast, Nat.cast_sub hpacking]
    linarith only [hreal]
  have hMarea : (M : ℝ) = (N : ℝ) * (sphericalMeasure d).real U := by
    have hh := congrArg ENNReal.toReal hM
    rw [residualPhysicalBackground_mass_formula d N R hRN U, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Nat.cast_nonneg N), ENNReal.toReal_natCast] at hh
    exact hh.symm
  have hMsmall : (M : ℝ) ≤ eta * (N : ℝ) := by
    have hmσ : (sphericalMeasure d).real U < eta := ENNReal.toReal_lt_of_lt_ofReal hmiss
    rw [hMarea]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  obtain ⟨Qres, hresprob, hresgood, hresmean, hresi, hrescost⟩ :=
    hrb U hU M hM
  let counts : Fin (J + 1) → ℕ := Fin.cases M (fun _ => m ^ d)
  let laws : (i : Fin (J + 1)) → Measure (Fin (counts i) → Rd (d + 1)) :=
    fun i => Fin.cases (motive := fun i => Measure (Fin (counts i) → Rd (d + 1)))
      Qres (fun j => Qmain j) i
  let means : Fin (J + 1) → FiniteMeasure (Rd (d + 1)) :=
    Fin.cases (residualPhysicalBackground d R U) ν
  let patches : Fin (J + 1) → Set (RieszShowcase.Sphere d) := Fin.cases U C
  let B : Fin (J + 1) → Set (Rd (d + 1)) :=
    fun i => (fun x : RieszShowcase.Sphere d => R • x.val) '' patches i
  let Sph : Set (Rd (d + 1)) := {x | ‖x‖ = R}
  have hprob (i : Fin (J + 1)) : IsProbabilityMeasure (laws i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hresprob
    · exact (hmain j).1
  have hgood (i : Fin (J + 1)) : ∀ᵐ x ∂laws i, Function.Injective x ∧ ∀ j, x j ∈ B i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hresgood
    · exact (hmain j).2.1
  have hmean (i : Fin (J + 1)) : tupleMeanMeasure (d + 1) (counts i) (laws i) =
      (means i : Measure (Rd (d + 1))) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [laws, means, counts, Fin.cases_zero] using hresmean
    · simpa only [laws, means, counts, Fin.cases_succ] using (hmain j).2.2.1
  have hmeansum : (∑ i, (means i : Measure (Rd (d + 1)))) =
      (negativeSphericalBackground d R : Measure (Rd (d + 1))) := by
    simpa only [Fin.sum_univ_succ, means, Fin.cases_zero, Fin.cases_succ, add_comm] using hpart
  have hcount : ∑ i, counts i = N := by
    simpa only [Fin.sum_univ_succ, counts, Fin.cases_zero, Fin.cases_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, M] using Nat.sub_add_cancel hpacking
  have hBdisjoint : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    physicalSphereImages_pairwise_disjoint d (J + 1) R hR patches
      (complement_cons_pairwise_disjoint J C hdisjoint)
  have hSph : MeasurableSet Sph := measurableSet_eq_fun continuous_norm.measurable measurable_const
  have hBsub (j : Fin (J + 1)) : B j ⊆ Sph := by
    rintro x ⟨y, hy, rfl⟩
    simp only [Sph, Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR, y.property, mul_one]
  have hcost (i : Fin (J+1)) : Integrable (cellCost (d+1) (counts i) (means i)) (laws i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hresi
    · exact (hmain j).2.2.2.1
  have hself (i : Fin (J+1)) : Integrable (cellCost (d+1) (counts i)
      (tupleMeanMeasure (d+1) (counts i) (laws i))) (laws i) := (hmean i).symm ▸ hcost i
  have hmeansum' : (∑ i, tupleMeanMeasure (d+1) (counts i) (laws i)) =
      (negativeSphericalBackground d R : Measure (Rd (d+1))) := by simp only [hmean, hmeansum]
  obtain ⟨QT, hp, hg, hm', hi', he'⟩ := assemble_laws (d+1) (J+1) N counts hcount laws hprob B
    hBdisjoint Sph hBsub hgood (negativeSphericalBackground d R) hmeansum'
    (LogSpherePair.prod_integrable d N hd R hR hRN)
    (fun z hz => (LogSpherePair.section_of_norm d N hd R hR hRN z hz).1) hself hSph
  let E := ∫ x, LogCube.energy d m x ∂Q
  let c := E / (m:ℝ)^d
  let H := 8*δ*(m:ℝ)^d
  have hcostsum : (∫ x, cellCost (d+1) N (negativeSphericalBackground d R) x ∂QT) ≤
      (J:ℝ) * (E + 8*δ*((m^d:ℕ):ℝ)^2) + slope * M + overhead * N := by
    change (∫ x, tupleDiscrepancyCross .. ∂QT) ≤ _
    rw [he']
    simp only [hmean]
    rw [Fin.sum_univ_succ]
    simp only [counts, laws, means, Fin.cases_zero, Fin.cases_succ]
    have hc := Finset.sum_le_sum (s := Finset.univ) (fun j hj => (hmain j).2.2.2.2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    change (∫ x, cellCost _ _ _ x ∂Qres) + _ ≤ _
    convert add_le_add hrescost hc using 1 <;> first | rfl | ring
  have he : (m:ℝ)^d * c = E := by
    dsimp only [c]
    field_simp [(pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d).ne']
  have hcounts : (M:ℝ) + (J:ℝ) * (m:ℝ)^d = (N:ℝ) := by
    exact_mod_cast (show M + J*m^d = N from Nat.sub_add_cancel hpacking)
  have hMH : 0 ≤ (M:ℝ)*H := mul_nonneg (Nat.cast_nonneg _) (by dsimp [H]; positivity)
  have hmjc : (M:ℝ)*(-c) ≤ (M:ℝ)*|c| := mul_le_mul_of_nonneg_left (neg_le_abs c) (Nat.cast_nonneg _)
  have hpaid := mul_le_mul_of_nonneg_right hMsmall (add_nonneg (abs_nonneg c) hsl)
  refine ⟨QT, hp, hg, hm', hi', (div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).2 ?_⟩
  change _ ≤ (c + H + (|c| + slope)*eta + overhead) * N
  rw [← he, Nat.cast_pow] at hcostsum
  have hmul := congrArg (fun t : ℝ => t*(c+H)) hcounts
  dsimp only [H] at hmul hMH ⊢
  nlinarith only [hcostsum, hmul, hMH, hmjc, hpaid]


/-- For every sufficiently large N the retained physical chart cells can be used
at the same prescribed cube size and distortion. -/
theorem eventually_from_fixed_cell (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (δ eta slope overhead : ℝ) (hδ : 0 < δ) (hδh : δ ≤ 1/2) (heta : 0 < eta)
    (hsl : 0 ≤ slope)
    (hbud : ∀ᶠ N : ℕ in atTop, BoundaryBudget d N (sphericalRadius d N) slope overhead)
    (Q : Measure (Fin (m ^ d) → Rd d)) (hQ : TupleBalancedAdmissible d m Q)
    (hi : Integrable (LogCube.energy d m) Q) :
    ∀ᶠ N : ℕ in atTop, logNormalizedEnergy d N ≤
      (∫ x, LogCube.energy d m x ∂Q) / (m:ℝ)^d + 8*δ*(m:ℝ)^d +
        (|(∫ x, LogCube.energy d m x ∂Q) / (m:ℝ)^d| + slope)*eta + overhead := by
  have hδ1 : δ < 1 := by linarith
  filter_upwards [eventually_exists_positiveSphericalGrid d hd (m : ℝ) δ eta
    (Nat.cast_pos.mpr hm) hδ hδ1 heta,
    hbud,
    eventually_gt_atTop (0 : ℕ)] with N hgrid hB hN
  obtain ⟨k, D, F, I, hD, hdisjoint, harea, hmetric, hcell, hmiss⟩ := hgrid
  let e : Fin (Fintype.card (Σ i, ↥(I i))) ≃ (Σ i, ↥(I i)) :=
    (Fintype.equivFin (Σ i, ↥(I i))).symm
  have hcell' (j : Fin (Fintype.card (Σ i, ↥(I i)))) :
      latticeCell d ((m : ℝ) / sphericalRadius d N) 0 (e j).2.val ⊆ D (e j).1 :=
    subset_closure.trans (hcell (e j).1 (e j).2.val (e j).2.property)
  have hdisjoint' : Pairwise (fun i j => Disjoint
      (F (e i).1 '' latticeCell d ((m : ℝ) / sphericalRadius d N) 0 (e i).2.val)
      (F (e j).1 '' latticeCell d ((m : ℝ) / sphericalRadius d N) 0 (e j).2.val)) :=
    fun i j hij => retained_spherical_cells_pairwise_disjoint d k _
      (div_pos (Nat.cast_pos.mpr hm) (sphericalRadius_pos d N hN)) D F I
      (fun i => (hD i).2.2.2) (fun i z hz => subset_closure.trans (hcell i z hz)) hdisjoint
      (fun h => hij (e.injective h))
  have hunion : (⋃ j, F (e j).1 '' latticeCell d ((m : ℝ) / sphericalRadius d N) 0 (e j).2.val) =
      ⋃ i, ⋃ z ∈ I i, F i '' latticeCell d ((m : ℝ) / sphericalRadius d N) 0 z := by
    rw [e.surjective.iUnion_comp (fun a : Σ i, ↥(I i) =>
      F a.1 '' latticeCell d ((m : ℝ) / sphericalRadius d N) 0 a.2.val), Set.iUnion_sigma]
    simp only [Set.iUnion_subtype]
  obtain ⟨QT, hQT, hQTgood, _, hQTi, hbound⟩ :=
    spherical_tuple_of_cells d m N (Fintype.card (Σ i, ↥(I i))) hd δ (sphericalRadius d N)
      eta slope overhead hm hN hδ.le hδh (sphericalRadius_pos d N hN)
      (sphericalRadius_area_normalization d N (by omega)) hsl hB
      (fun j => D (e j).1) (fun j => F (e j).1) (fun j => (e j).2.val)
      (fun j => (hD (e j).1).1.measurableSet) (fun j => (hD (e j).1).2.2.1)
      (fun j => (hD (e j).1).2.2.2) (fun j => harea (e j).1) hcell'
      (fun j => hmetric (e j).1) hdisjoint' (by simpa only [hunion] using hmiss) Q hQ hi
  letI : IsProbabilityMeasure QT := hQT
  have hopt := log_physical_law_optimal_le d N hd hN QT hQTgood hQTi
  exact (le_div_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).2 (by simpa only [cellCost, mul_comm] using hopt) |>.trans hbound


theorem eventually_boundary_budget (d : ℕ) (hd : 2 ≤ d) (A : ResidualSphericalAtlas d)
    (r : ℝ) (hr : 1 ≤ r) :
    let C := residualSphericalFillingConstant d A 1
    ∀ᶠ N : ℕ in atTop, BoundaryBudget d N (sphericalRadius d N)
      (C*r) ((C/omega d)*r^(1-(d:ℝ))) := by
  intro C
  filter_upwards [(sphericalRadius_tendsto_atTop d (by omega)).eventually (eventually_ge_atTop r),
    eventually_gt_atTop (0 : ℕ)] with N hRlarge hN
  let R := sphericalRadius d N
  have hRN : R^d * omega d = (N:ℝ) := sphericalRadius_area_normalization d N (by omega)
  intro U hU M hM
  obtain ⟨Q,hQ,hg,hm,_,hi,hE⟩ := exists_log_residual_cross_filling d hd A r R hr hRlarge
    (sphericalRadius_pos d N hN) U hU M hM
  refine ⟨Q,hQ,hg,hm,hi,hE.trans ?_⟩
  change C*(r*M+R^d*r^(1-(d:ℝ))) ≤ (C*r)*M + (C/omega d*r^(1-(d:ℝ)))*N
  rw [← hRN]
  field_simp [(omega_pos d).ne']
  ring_nf
  rfl

/-- The physical logarithmic configurations give the sharp upper bound at
every large integer N in terms of the balanced cube infimum. -/
theorem eventually_log_energy_lt_of_bStar_lt (d : ℕ) (hd : 2 ≤ d) (b : ℝ)
    (hb : LogCube.bStar d < b) : ∀ᶠ N : ℕ in atTop, logNormalizedEnergy d N < b := by
  let ε := (b - LogCube.bStar d) / 8
  have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by norm_num)
  obtain ⟨m,hm,v,⟨Q,hQ,hi,rfl⟩,hc⟩ := LogCube.exists_cost_lt_bStar_add d hd ε hε
  let c := (∫ x, LogCube.energy d m x ∂Q)/(m:ℝ)^d
  have hA : Nonempty (ResidualSphericalAtlas d) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    exact exists_residualSphericalAtlas k
  let A := Classical.choice hA
  let C := residualSphericalFillingConstant d A 1
  have hqd : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hC : 0 < C := residualSphericalFillingConstant_pos d A 1 (by norm_num) hqd
  have hbulkLimit : Tendsto (fun r : ℝ => (C / omega d) * r ^ (1 - (d : ℝ)))
      atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hqd)).const_mul (C / omega d)
  obtain ⟨r, hr, hbulk⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hbulkLimit.eventually (gt_mem_nhds hε))).exists
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let eta := ε / (|c| + C * r + 1)
  have hdeneta : 0 < |c| + C * r + 1 := by positivity
  have heta : 0 < eta := div_pos hε hdeneta
  have hetaEq : (|c|+C*r+1)*eta=ε := by dsimp only [eta]; field_simp [hdeneta.ne']
  have hetacost : (|c|+C*r)*eta < ε := by nlinarith only [hetaEq, heta]
  let H := 8*(m:ℝ)^d
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hdenδ : 0 < H+1 := by linarith
  let δ := min (1/4:ℝ) (ε/(H+1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hdenδ)
  have hδh : δ ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hδprod : δ*(H+1) ≤ ε := (le_div_iff₀ hdenδ).mp (min_le_right _ _)
  have hδcost : δ*H < ε := by nlinarith only [hδprod,hδ]
  have h := eventually_from_fixed_cell d m hd hm δ eta (C*r) ((C/omega d)*r^(1-(d:ℝ)))
    hδ hδh heta (mul_nonneg hC.le hrpos.le) (eventually_boundary_budget d hd A r hr) Q hQ hi
  filter_upwards [h] with N hN
  apply hN.trans_lt
  change c + 8*δ*(m:ℝ)^d + (|c|+C*r)*eta + (C/omega d)*r^(1-(d:ℝ)) < b
  change c < LogCube.bStar d + ε at hc
  dsimp only [ε] at hc hetacost hδcost hbulk hε
  dsimp only [H] at hδcost
  nlinarith only [hc, hetacost, hδcost, hbulk, hε]


end SphericalRiesz.LogTransport
