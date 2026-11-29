import Riesz.Logarithmic.Cube
import Riesz.Logarithmic.Fallback
import Riesz.Negative.SamplingEnergy
import Riesz.Negative.ReverseCubeMixture

/-! Expected logarithmic energy of the independent residual repair law. -/
noncomputable section

open MeasureTheory RieszShowcase Riesz.Negative SphericalRiesz.LogCube
open scoped ENNReal

namespace SphericalRiesz.Localization

/-- Exact first marginal contribution for independent samples. -/
theorem iid_sum_integral (d n : ℕ) (β : Measure (Rd d)) [IsProbabilityMeasure β]
    (f : Rd d → ℝ) (hf : Integrable f β) :
    let Q := Measure.pi (fun _ : Fin n => β)
    Integrable (fun x : Fin n → Rd d => ∑ i, f (x i)) Q ∧
    (∫ x : Fin n → Rd d, ∑ i, f (x i) ∂Q) = (n : ℝ) * ∫ y, f y ∂β := by
  intro Q
  have hi (i : Fin n) : Integrable (fun x : Fin n → Rd d => f (x i)) Q :=
    (measurePreserving_eval (fun _ : Fin n => β) i).integrable_comp_of_integrable hf
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin n) : (∫ x : Fin n → Rd d, f (x i) ∂Q) = ∫ y, f y ∂β :=
    integral_comp_eval hf.aestronglyMeasurable
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The exact ordered factorial contribution. The diagonal has zero kernel and
each of the other ordered labels has product law. -/
theorem iid_pair_integral (d n : ℕ) (β : Measure (Rd d)) [IsProbabilityMeasure β]
    (k : Rd d → Rd d → ℝ) (hdiag : ∀ x, k x x = 0)
    (hk : Integrable (fun z : Rd d × Rd d => k z.1 z.2) (β.prod β)) :
    let Q := Measure.pi (fun _ : Fin n => β)
    let F := fun x : Fin n → Rd d => ∑ i, ∑ j, k (x i) (x j)
    Integrable F Q ∧ (∫ x, F x ∂Q) =
      (n : ℝ) * ((n : ℝ) - 1) * ∫ z : Rd d × Rd d, k z.1 z.2 ∂β.prod β := by
  intro Q F
  let I := ∫ z : Rd d × Rd d, k z.1 z.2 ∂β.prod β
  have hi (i j : Fin n) : Integrable (fun x : Fin n → Rd d => k (x i) (x j)) Q := by
    by_cases hij : i = j
    · simp [hij, hdiag]
    · exact (pointFamily_pair_measurePreserving d n (fun _ => β) i j hij)
        |>.integrable_comp_of_integrable hk
  have he (i j : Fin n) : (∫ x : Fin n → Rd d, k (x i) (x j) ∂Q) =
      if i = j then 0 else I := by
    by_cases hij : i = j
    · simp [hij, hdiag]
    · rw [if_neg hij]
      exact pointFamily_integral_pair d n (fun _ => β) i j hij _ hk
  have hrow (i : Fin n) : Integrable (fun x : Fin n → Rd d => ∑ j, k (x i) (x j)) Q :=
    integrable_finsetSum _ (fun j _ => hi i j)
  refine ⟨integrable_finsetSum _ (fun i _ => hrow i), ?_⟩
  change (∫ x : Fin n → Rd d, ∑ i, ∑ j, k (x i) (x j) ∂Q) = n * ((n : ℝ) - 1) * I
  rw [integral_finsetSum _ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  have hrow' (i : Fin n) : (∑ j : Fin n, if i = j then (0 : ℝ) else I) = n * I - I := by
    calc
      _ = ∑ j : Fin n, (I - if i = j then I else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j <;> simp [hij]
      _ = _ := by simp [Finset.sum_sub_distrib]
  simp only [hrow', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


/-- Independent sampling formula for the actual logarithmic cube energy;
the two mixed integrals have the full count and the particle term has factorial count. -/
theorem iid_log_cube_energy (d m : ℕ) (β : Measure (Rd d)) [IsProbabilityMeasure β]
    (hββ : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (β.prod β))
    (hβν : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2)
      (β.prod (volume.restrict (cube d m))))
    (hνβ : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2)
      ((volume.restrict (cube d m)).prod β)) :
    let n := m ^ d
    let Q := Measure.pi (fun _ : Fin n => β)
    let ν := volume.restrict (cube d m)
    let f := fun z : Rd d × Rd d => logKernel d z.1 z.2
    Integrable (energy d m) Q ∧ (∫ x, energy d m x ∂Q) =
      (n : ℝ) * ((n : ℝ) - 1) * (∫ z, f z ∂β.prod β) -
      n * (∫ z, f z ∂β.prod ν) - n * (∫ z, f z ∂ν.prod β) + ∫ z, f z ∂ν.prod ν := by
  intro n Q ν f
  letI : IsFiniteMeasure ν := cube_background_isFiniteMeasure d m
  let A := fun x : Fin n → Rd d => ∑ i, ∑ j, logKernel d (x i) (x j)
  let B := fun x : Fin n → Rd d => ∑ i, ∫ y, logKernel d (x i) y ∂ν
  let G := fun x : Fin n → Rd d => ∑ i, ∫ y, logKernel d y (x i) ∂ν
  let D := ∫ z, f z ∂ν.prod ν
  have he : energy d m = fun x => A x - B x - G x + D := by
    funext x
    simp only [energy, tupleDiscrepancyCross, integral_tupleCounting]
    rfl
  have hA := iid_pair_integral d n β (logKernel d) (logKernel_self d) hββ
  have hB := iid_sum_integral d n β (fun x => ∫ y, logKernel d x y ∂ν) hβν.integral_prod_left
  have hG := iid_sum_integral d n β (fun y => ∫ x, logKernel d x y ∂ν) hνβ.integral_prod_right
  have hai : Integrable A Q := hA.1
  have hbi : Integrable B Q := hB.1
  have hgi : Integrable G Q := hG.1
  rw [he]
  refine ⟨((hai.sub hbi).sub hgi).add (integrable_const D), ?_⟩
  have hab : Integrable (fun x => A x - B x) Q := hai.sub hbi
  have habg : Integrable (fun x => A x - B x - G x) Q := hab.sub hgi
  rw [integral_add habg (integrable_const D),
    integral_sub hab hgi, integral_sub hai hbi,
    show (∫ x, A x ∂Q) = _ from hA.2,
    show (∫ x, B x ∂Q) = _ from hB.2,
    show (∫ x, G x ∂Q) = _ from hG.2,
    ← integral_prod f hβν, ← integral_prod_symm f hνβ, integral_const, probReal_univ, one_smul]


/-- Scaling the logarithmic reference on a residual probability measure dominated
by uniform density `1/(p m^d)`. The additive `-log m` is retained for cancellation. -/
theorem scaled_log_potential_bound (d : ℕ) (hd : 2 ≤ d) (m p : ℝ) (hm : 0 < m)
    (hp : 0 < p) (hp1 : p ≤ 1) (β : Measure (Rd d)) [IsProbabilityMeasure β]
    [NullSingletonClass β] (hβ : β ≤ ENNReal.ofReal ((p * m^d)⁻¹) • volume)
    (x : Rd d) (hi : Integrable (fun y => logKernel d x y) β) :
    (∫ y, logKernel d x y ∂β) ≤ Real.log (1 / p) +
      (∫ z : Rd d, inverseBall z) - Real.log m := by
  let H := fun y : Rd d => inverseBall (m⁻¹ • (y - x))
  have hHd : 2 ≤ Module.finrank ℝ (Rd d) := by simpa only [Rd, finrank_euclideanSpace_fin] using hd
  have hbase := integrable_inverseBall (μ := (volume : Measure (Rd d))) hHd
  have hI : Integrable H (volume : Measure (Rd d)) :=
    (hbase.comp_smul (inv_ne_zero hm.ne')).comp_sub_right x
  have hInt : (∫ y, H y) = m^d * ∫ z : Rd d, inverseBall z := by
    change (∫ y : Rd d, (fun w : Rd d => inverseBall (m⁻¹ • w)) (y - x)) = _
    rw [integral_sub_right_eq_self (fun w : Rd d => inverseBall (m⁻¹ • w)) x,
      Measure.integral_comp_inv_smul_of_nonneg _ _ hm.le]
    simp only [Rd, finrank_euclideanSpace_fin, smul_eq_mul]
  have hDom := hI.smul_measure (c := ENNReal.ofReal ((p*m^d)⁻¹)) ENNReal.ofReal_ne_top
  have hβI : Integrable H β := hDom.mono_measure hβ
  have hN : 0 ≤ (p * m^d)⁻¹ := inv_nonneg.mpr (mul_nonneg hp.le (pow_nonneg hm.le _))
  have hBound : (∫ y, H y ∂β) ≤ (p * m^d)⁻¹ * (m^d * ∫ z : Rd d, inverseBall z) := by
    have hh : (∫ y, H y ∂β) ≤ ∫ y, H y ∂(ENNReal.ofReal ((p*m^d)⁻¹) • volume) :=
      integral_mono_measure hβ (Filter.Eventually.of_forall fun y => inverseBall_nonneg
      (m⁻¹ • (y-x))) hDom
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hN, smul_eq_mul, hInt] using hh
  have hPt : ∀ᵐ y ∂β, logKernel d x y ≤ Real.log (1/p) + p * H y - Real.log m := by
    filter_upwards [β.ae_ne x] with y hy
    have hc := (le_max_left _ _).trans (log_posPart_bound p hp hp1 (m⁻¹ • (y-x)))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le),
      Real.log_mul (inv_ne_zero hm.ne') (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)),
      Real.log_inv] at hc
    rw [logKernel, norm_sub_rev x y]
    dsimp only [H]
    linarith only [hc]
  have hCmp := integral_mono_ae hi
    (((integrable_const (Real.log (1/p))).add (hβI.const_mul p)).sub
      (integrable_const (Real.log m))) hPt
  have hA : Integrable (fun y => Real.log (1/p) + p * H y) β :=
    (integrable_const _).add (hβI.const_mul p)
  change _ ≤ (∫ y, Real.log (1/p) + p * H y - Real.log m ∂β) at hCmp
  rw [integral_sub hA (integrable_const _),
    integral_add (integrable_const _) (hβI.const_mul p), integral_const_mul] at hCmp
  simp only [integral_const, probReal_univ, one_smul] at hCmp
  have hb := mul_le_mul_of_nonneg_left hBound hp.le
  have hcancel : p * ((p * m^d)⁻¹ * (m^d * ∫ z : Rd d, inverseBall z)) =
      ∫ z : Rd d, inverseBall z := by field_simp
  rw [hcancel] at hb
  linarith only [hCmp, hb]


/-- The tuple calculation is also the cost of the existing unlabelled iid repair law. -/
theorem iid_counting_energy_transfer (d m : ℕ) (hd : 2 ≤ d)
    (β : Measure (Rd d)) [IsProbabilityMeasure β] (hs : β (cube d (m : ℝ))ᶜ = 0)
    (hi : Integrable (energy d m) (Measure.pi (fun _ : Fin (m^d) => β))) :
    Integrable (measureEnergy d m) (iidCountingLaw d (m^d) β) ∧
      (∫ μ, measureEnergy d m μ ∂iidCountingLaw d (m^d) β) =
      ∫ x, energy d m x ∂Measure.pi (fun _ : Fin (m^d) => β) := by
  let Q := Measure.pi (fun _ : Fin (m^d) => β)
  have hb : ∀ᵐ y ∂β, y ∈ cube d (m : ℝ) := by rwa [ae_iff]
  have hsupp : ∀ᵐ x ∂Q, ∀ i, x i ∈ cube d (m : ℝ) :=
    ae_all_iff.mpr (fun i => (measurePreserving_eval (fun _ : Fin (m^d) => β) i).quasiMeasurePreserving.ae hb)
  have heq : measureEnergy d m ∘ tupleCounting d (m^d) =ᵐ[Q] energy d m :=
    hsupp.mono (fun x hx => measureEnergy_tuple d m hd x hx)
  have hmeas : AEStronglyMeasurable (measureEnergy d m) (iidCountingLaw d (m^d) β) :=
    (measureEnergy_measurable d m).aestronglyMeasurable
  have hcount := (measurable_tupleCounting d (m^d)).aemeasurable (μ := Q)
  exact ⟨(integrable_map_measure hmeas hcount).mpr (hi.congr heq.symm),
    (integral_map hcount hmeas).trans (integral_congr_ae heq)⟩

/-- The balanced good-window/exceptional-sampling mixture is a genuine cube competitor,
including when the residual measure is zero. -/
theorem residual_mixture_cube_bound (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : ConfigurationLaw d) [IsFiniteMeasure A]
    (hA : ∀ᵐ μ ∂A, IsSimpleConfiguration d μ ∧
      μ (cube d (m : ℝ))ᶜ = 0 ∧ μ Set.univ = (m^d : ℕ))
    (ν : Measure (Rd d)) (hmean : ∀ D : Set (Rd d), MeasurableSet D →
      (∫⁻ μ, μ D ∂A) = ν D) (θ : ℝ≥0∞) (hθ : θ ≠ ∞)
    (hdom : θ • ν ≤ volume.restrict (cube d (m : ℝ))) (hi : Integrable (measureEnergy d m) A)
    (L : ℝ) :
    let η := volume.restrict (cube d (m : ℝ)) - θ • ν
    let r := η Set.univ * ((m^d : ℕ) : ℝ≥0∞)⁻¹
    let B := iidCountingLaw d (m^d) ((η Set.univ)⁻¹ • η)
    (η Set.univ ≠ 0 → Integrable (measureEnergy d m) B ∧
      (∫ μ, measureEnergy d m μ ∂B) ≤ L) →
    bLog d m ≤ θ.toReal * (∫ μ, measureEnergy d m μ ∂A) + r.toReal * L := by
  intro η r B hF
  let e := measureEnergy d m
  let ρ := volume.restrict (cube d (m : ℝ))
  letI : IsFiniteMeasure ρ := cube_background_isFiniteMeasure d m
  letI : IsFiniteMeasure η := isFiniteMeasure_of_le ρ (Measure.sub_le (μ := ρ) (ν := θ • ν))
  have hr : r ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top η Set.univ)
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast (pow_pos hm d).ne'))
  let P := cubeResidualIIDMixture d m A θ ν
  have hP : BalancedAdmissible d m P :=
    cubeResidualIIDMixture_balanced d m (by omega) hm A hA ν hmean θ hdom
  have hf : Integrable e P ∧ (∫ μ, e μ ∂P) ≤ θ.toReal * (∫ μ, e μ ∂A) + r.toReal * L := by
    change Integrable e (θ • A + r • B) ∧
      (∫ μ, e μ ∂(θ • A + r • B)) ≤ _
    by_cases hη : η Set.univ = 0
    · have hr0 : r = 0 := by simp [r,hη]
      simp only [hr0, zero_smul, add_zero, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_zero, zero_mul, le_refl, and_true]
      exact hi.smul_measure hθ
    · obtain ⟨hBi,hcost⟩ := hF hη
      refine ⟨(hi.smul_measure hθ).add_measure (hBi.smul_measure hr), ?_⟩
      rw [integral_add_measure (hi.smul_measure hθ) (hBi.smul_measure hr),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost ENNReal.toReal_nonneg)
  exact (csInf_le (energyValues_bddBelow d m hd)
    (mem_energyValues_of_law d m hd P hP hf.1)).trans hf.2


private theorem cube_pair_integrable (d m : ℕ) (hd : 2 ≤ d)
    (β γ : Measure (Rd d)) [IsFiniteMeasure β] [IsFiniteMeasure γ]
    (c e : ℝ≥0∞) (hc : c ≠ ∞) (he : e ≠ ∞)
    (hβ : β ≤ c • volume.restrict (cube d m)) (hγ : γ ≤ e • volume.restrict (cube d m)) :
    Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (β.prod γ) := by
  let ν := volume.restrict (cube d (m : ℝ))
  letI : IsFiniteMeasure ν := cube_background_isFiniteMeasure d m
  have hS : ν (cube d (m : ℝ))ᶜ = 0 := by
    simp only [ν, Measure.restrict_apply (measurableSet_cube d (m : ℝ)).compl,
      Set.compl_inter_self, measure_empty]
  have hi := logKernel_prod_integrable_of_concentrated d hd ν ν Measure.restrict_le_self
    _ (cube_isBounded d _) hS hS
  have hdomprod : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2)
      ((c • ν).prod (e • ν)) := by
    rw [Measure.prod_smul_left, Measure.prod_smul_right]
    exact (hi.smul_measure he).smul_measure hc
  exact hdomprod.mono_measure (Measure.prod_mono hβ hγ)

private theorem scaled_log_pair_upper (d : ℕ) (hd : 2 ≤ d) (m p : ℝ) (hm : 0 < m)
    (hp : 0 < p) (hp1 : p ≤ 1) (α β : Measure (Rd d)) [IsProbabilityMeasure α]
    [IsProbabilityMeasure β] [NullSingletonClass β]
    (hβ : β ≤ ENNReal.ofReal ((p*m^d)⁻¹) • volume)
    (hi : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (α.prod β)) :
    (∫ z : Rd d × Rd d, logKernel d z.1 z.2 ∂α.prod β) ≤
      Real.log (1/p) + (∫ z : Rd d, inverseBall z) - Real.log m := by
  rw [integral_prod _ hi]
  have hb := integral_mono_ae hi.integral_prod_left (integrable_const _)
    ((hi.prod_right_ae).mono fun x hx => scaled_log_potential_bound d hd m p hm hp hp1 β hβ x hx)
  simpa only [integral_const, probReal_univ, one_smul] using hb

private theorem cube_log_pair_lower (d m : ℕ) (hm : 0 < m) (α β : Measure (Rd d))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : α (cube d (m : ℝ))ᶜ = 0) (hβ : β (cube d (m : ℝ))ᶜ = 0)
    (hi : Integrable (fun z : Rd d × Rd d => logKernel d z.1 z.2) (α.prod β)) :
    -(Real.sqrt d + Real.log m) ≤ ∫ z : Rd d × Rd d, logKernel d z.1 z.2 ∂α.prod β := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hdiam (x : Rd d) (hx : x ∈ cube d (m : ℝ)) (y : Rd d) (hy : y ∈ cube d (m : ℝ)) :
      ‖x-y‖ ≤ Real.sqrt d*(m : ℝ) := by
    have hc (i : Fin d) : |x i-y i| ≤ (m : ℝ) :=
      abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2], by linarith [(hy i).1,(hx i).2]⟩
    have hsquare : ‖x-y‖^2 ≤ (d : ℝ)*(m : ℝ)^2 := by
      calc
        _ = ∑ i : Fin d, (x i-y i)^2 := EuclideanSpace.real_norm_sq_eq (x-y)
        _ ≤ ∑ _i : Fin d, (m : ℝ)^2 := Finset.sum_le_sum (fun i _ => by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hmR.le).2 (hc i))
        _ = _ := by simp
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hmR.le)).mp
      (by simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)] using hsquare)
  have hdist := Riesz.Analysis.ae_distance_le_of_concentrated α β (cube d (m : ℝ))
    (Real.sqrt d*m) hα hβ hdiam
  have hPt : ∀ᵐ z : Rd d × Rd d ∂α.prod β, -(Real.sqrt d + Real.log m) ≤ logKernel d z.1 z.2 := by
    filter_upwards [hdist] with z hz
    rw [logKernel, neg_le_neg_iff]
    by_cases h : ‖z.1-z.2‖ = 0
    · rw [h, Real.log_zero]
      exact add_nonneg (Real.sqrt_nonneg _) hl
    · have hlog := Real.log_le_self (div_nonneg (norm_nonneg (z.1-z.2)) hmR.le)
      rw [Real.log_div h hmR.ne'] at hlog
      linarith only [hlog, (div_le_iff₀ hmR).mpr hz]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (integrable_const _) hi hPt


/-- Uniform exceptional-branch budget in the original side-`m` cube. The two
mixed terms cancel the quadratic contribution of `log m`, leaving exactly
`m^d log m` from the missing particle diagonals. -/
theorem iid_log_cube_budget (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (β : Measure (Rd d)) [IsProbabilityMeasure β]
    [NullSingletonClass β]
    (hβ : β ≤ ENNReal.ofReal ((p * (m : ℝ)^d)⁻¹) • volume.restrict (cube d m)) :
    let N : ℝ := (m : ℝ)^d
    let Q := Measure.pi (fun _ : Fin (m^d) => β)
    Integrable (energy d m) Q ∧
      (∫ x, energy d m x ∂Q) ≤ N^2 *
        (Real.log (1/p) + 2 * (∫ z : Rd d, inverseBall z) + 2 * Real.sqrt d) +
        N * Real.log m := by
  intro N Q
  let ν := volume.restrict (cube d (m : ℝ))
  let γ := cubeUniform d m
  let f := fun z : Rd d × Rd d => logKernel d z.1 z.2
  let a := ENNReal.ofReal ((p*(m : ℝ)^d)⁻¹)
  let b := ((m : ℝ≥0∞)^d)⁻¹
  letI : IsFiniteMeasure ν := cube_background_isFiniteMeasure d m
  letI : IsProbabilityMeasure γ := cubeUniform_probability d m hm
  letI : NullSingletonClass γ := cubeUniform_nullSingletonClass d m (by omega)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN : 1 ≤ N := one_le_pow₀ (by exact_mod_cast hm)
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hNne : ((m : ℝ≥0∞)^d) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  have hb : b ≠ ∞ := ENNReal.inv_ne_top.mpr hNne
  have hbg : γ ≤ b • ν := le_rfl
  have hvol : ν ≤ (1 : ℝ≥0∞) • ν := by simp
  have hS : ν (cube d (m : ℝ))ᶜ = 0 := by
    simp only [ν, Measure.restrict_apply (measurableSet_cube d (m : ℝ)).compl,
      Set.compl_inter_self, measure_empty]
  have hβS : β (cube d (m : ℝ))ᶜ = 0 := by
    apply le_antisymm ((hβ _).trans ?_) bot_le
    change _ * ν _ ≤ 0
    rw [hS, mul_zero]
  have hγS : γ (cube d (m : ℝ))ᶜ = 0 := by
    change (b • ν) _ = 0
    simp only [Measure.smul_apply, smul_eq_mul, hS, mul_zero]
  have bb := cube_pair_integrable d m hd β β a a ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hβ hβ
  have bν := cube_pair_integrable d m hd β ν a 1 ENNReal.ofReal_ne_top (by simp) hβ hvol
  have νb := cube_pair_integrable d m hd ν β 1 a (by simp) ENNReal.ofReal_ne_top hvol hβ
  obtain ⟨hi,he⟩ := iid_log_cube_energy d m β bb bν νb
  refine ⟨hi, ?_⟩
  let I := fun α β₂ : Measure (Rd d) => ∫ z, f z ∂α.prod β₂
  let C := ∫ z : Rd d, inverseBall z
  let H := Real.log (1/p)
  let L := Real.log m
  let K := Real.sqrt d
  have hγγ := cube_pair_integrable d m hd γ γ b b hb hb hbg hbg
  have bγ := cube_pair_integrable d m hd β γ a b ENNReal.ofReal_ne_top hb hβ hbg
  have γb := cube_pair_integrable d m hd γ β b a hb ENNReal.ofReal_ne_top hbg hβ
  have hbb : I β β ≤ H + C - L :=
    scaled_log_pair_upper d hd m p hmR hp hp1 β β
      (hβ.trans (fun S => mul_le_mul_right (Measure.restrict_le_self S) _)) bb
  have hbγ : -(K+L) ≤ I β γ := cube_log_pair_lower d m hm β γ hβS hγS bγ
  have hγb : -(K+L) ≤ I γ β := cube_log_pair_lower d m hm γ β hγS hβS γb
  have hγdom : γ ≤ ENNReal.ofReal ((1*(m : ℝ)^d)⁻¹) • volume := by
    change b • ν ≤ _
    simp only [one_mul, ENNReal.ofReal_inv_of_pos (pow_pos hmR _),
      ENNReal.ofReal_pow hmR.le, ENNReal.ofReal_natCast, ← show b = _ from rfl]
    exact fun S => mul_le_mul_right (Measure.restrict_le_self S) _
  have hgg : I γ γ ≤ C - L := by
    simpa only [one_div_one, Real.log_one, zero_add] using
      scaled_log_pair_upper d hd m 1 hmR zero_lt_one le_rfl γ γ hγdom hγγ
  have hν : ν = ((m^d : ℕ) : ℝ≥0∞) • γ := by
    change ν = ((m^d : ℕ) : ℝ≥0∞) • (b • ν)
    rw [Nat.cast_pow, smul_smul, ENNReal.mul_inv_cancel hNne (by finiteness), one_smul]
  change (∫ x, energy d m x ∂Q) = ((m^d : ℕ) : ℝ) * (((m^d : ℕ) : ℝ)-1) * I β β -
    ((m^d : ℕ) : ℝ) * I β ν - ((m^d : ℕ) : ℝ) * I ν β + I ν ν at he
  have hbν : I β ν = N * I β γ := by
    simp only [I,hν,Measure.prod_smul_right,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_natCast,Nat.cast_pow,ENNReal.toReal_pow,N]
  have hνb : I ν β = N * I γ β := by
    simp only [I,hν,Measure.prod_smul_left,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_natCast,Nat.cast_pow,ENNReal.toReal_pow,N]
  have hνν : I ν ν = N * (N * I γ γ) := by
    simp only [I,hν,Measure.prod_smul_left,Measure.prod_smul_right,integral_smul_measure,
      smul_eq_mul,ENNReal.toReal_natCast,Nat.cast_pow,ENNReal.toReal_pow,N]
  rw [he, hbν, hνb, hνν, Nat.cast_pow]
  change N*(N-1)*I β β - N*(N*I β γ) - N*(N*I γ β) + N*(N*I γ γ) ≤ N^2*(H+2*C+2*K)+N*L
  have hH : 0 ≤ H := Real.log_nonneg ((one_le_div₀ hp).2 hp1)
  have hC : 0 ≤ C := integral_nonneg inverseBall_nonneg
  nlinarith only [mul_le_mul_of_nonneg_left hbb (mul_nonneg hN0 (sub_nonneg.mpr hN)),
    mul_le_mul_of_nonneg_left hbγ (sq_nonneg N), mul_le_mul_of_nonneg_left hγb (sq_nonneg N),
    mul_le_mul_of_nonneg_left hgg (sq_nonneg N), mul_nonneg hN0 (add_nonneg hH hC)]

end SphericalRiesz.Localization
