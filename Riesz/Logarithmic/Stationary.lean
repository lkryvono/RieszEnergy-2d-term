import Riesz.Asymptotics.SphericalSharpLower

/-! Logarithmic Mellin energy of local limits on the sphere. -/

noncomputable section

open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Geometry
open scoped ENNReal Topology Classical CompactlySupported

namespace Riesz.Configuration

theorem eq_zero_of_le_of_nonneg_rpow_tail_lintegral_lt_top (s c : ℝ)
    (hs : 0 ≤ s) (hc : 0 < c) (a : ℝ≥0∞) (G : ℝ → ℝ≥0∞)
    (hG : ∀ u ∈ Set.Ioi c, a ≤ G u)
    (hfin : (∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1)) * G u) < ∞) :
    a = 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi c)] (fun u : ℝ => u ^ (s / 2 - 1)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun u hu => Real.rpow_nonneg (hc.le.trans hu.le) _)
  have hm : AEStronglyMeasurable (fun u : ℝ => u ^ (s / 2 - 1))
      (volume.restrict (Set.Ioi c)) := (measurable_id.pow_const _).aestronglyMeasurable
  have htop : (∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1))) = ∞ := by
    by_contra hne
    have hi : IntegrableOn (fun u : ℝ => u ^ (s / 2 - 1)) (Set.Ioi c) :=
      ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)⟩
    have hb := (integrableOn_Ioi_rpow_iff hc).mp hi
    linarith
  by_contra ha
  have hle : ∞ ≤ ∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1)) * G u := by
    calc
      ∞ = (∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1))) * a := by
        rw [htop, ENNReal.top_mul ha]
      _ ≤ ∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1)) * a :=
        lintegral_mul_const_le a _
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioi
        (fun u hu => mul_le_mul_right (hG u hu) _)
  exact hfin.not_ge hle

theorem expectedFactorialMeasure_diagonal_zero_of_nonneg_gaussian_tail_finite (d : ℕ)
    (P : Measure (CountingConfiguration d))
    (hsecond : ∀ n : ℕ,
      (∫⁻ μ, (μ.val (Metric.closedBall (0 : Rd d) (n : ℝ))) ^ 2 ∂P) < ∞)
    (s c : ℝ) (hs : 0 ≤ s) (hc : 0 < c)
    (hfinite : ∀ χ : C_c(Rd d × Rd d, ℝ), (∀ p, 0 ≤ χ p) →
      (∫⁻ u in Set.Ioi c, ENNReal.ofReal (u ^ (s / 2 - 1)) *
        ∫⁻ p, ENNReal.ofReal (χ p) *
          ENNReal.ofReal (Real.exp (-u * ‖p.2 - p.1‖ ^ (2 : ℕ)))
          ∂expectedFactorialMeasure d P hsecond) < ∞) :
    ∀ n : ℕ, expectedFactorialMeasure d P hsecond
      ((fun z : Rd d => (z, z)) '' Metric.closedBall 0 (n : ℝ)) = 0 := by
  intro n
  obtain ⟨χ, hχone, hχcompact, _hχsupport, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      ((isCompact_closedBall (0 : Rd d) (n : ℝ)).image
        (continuous_id.prodMk continuous_id)) isOpen_univ (Set.subset_univ _)
  exact eq_zero_of_le_of_nonneg_rpow_tail_lintegral_lt_top s c hs hc _ _
    (fun u _ => measure_diagonal_le_lintegral_gaussian d n _ ⟨χ, hχcompact⟩
      (fun z hz => hχone ⟨z, hz, rfl⟩) u)
    (hfinite ⟨χ, hχcompact⟩ (fun p => (hχrange p).1))


end Riesz.Configuration

namespace Riesz.Asymptotics

/-- Nonnegative term in the logarithmic energy of a stationary law. -/
def logStationaryMass (d : ℕ) (P : ConfigurationLaw d) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ * gaussianRemainder d P u

/-- Corresponding term for a finite spherical configuration at unit density. -/
def logSphericalMass (d N : ℕ) (x : Fin N → Sphere d) : ℝ≥0∞ :=
  ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u⁻¹ *
    ENNReal.ofReal (sphericalGaussianRemainder d N x u)

/-- Fatou comparison with the exact logarithmic weight, before adding the scalar reference. -/
theorem logStationaryMass_le_liminf_of_profile
    (d : ℕ) (hd : 2 ≤ d)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n)) (P : ConfigurationLaw d)
    (hsharp : ∀ u : ℝ, 0 < u → RieszShowcase.Q d P u ≤ atTop.liminf (fun n : ℕ =>
      ENNReal.ofReal (sphericalGaussianPairProfile d (N n) (x n).val u))) :
    logStationaryMass d P ≤ atTop.liminf (fun n => logSphericalMass d (N n) (x n).val) := by
  let w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal u⁻¹
  have hw : Measurable w := measurable_id.inv.ennreal_ofReal
  have hmeas (n : ℕ) : Measurable (fun u : ℝ => w u *
      ENNReal.ofReal (sphericalGaussianRemainder d (N n) (x n).val u)) :=
    hw.mul (((measurable_sphericalGaussianPairProfile d (N n) (x n).val).sub
      (((measurable_sphericalGaussianBackground d (N n) hd).sub
        measurable_const).max measurable_const)).ennreal_ofReal)
  have hpoint (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) :
      w u * gaussianRemainder d P u ≤ atTop.liminf (fun n : ℕ =>
        w u * ENNReal.ofReal (sphericalGaussianRemainder d (N n) (x n).val u)) := by
    have hmul : w u * atTop.liminf (fun n : ℕ =>
        ENNReal.ofReal (sphericalGaussianRemainder d (N n) (x n).val u)) ≤
        atTop.liminf (fun n : ℕ => w u *
          ENNReal.ofReal (sphericalGaussianRemainder d (N n) (x n).val u)) := by
      simpa only [Pi.mul_def, Filter.liminf_const] using
        (ENNReal.le_liminf_mul (u := fun _n : ℕ => w u)
          (v := fun n : ℕ => ENNReal.ofReal
            (sphericalGaussianRemainder d (N n) (x n).val u)) (f := atTop))
    exact (mul_le_mul_right
      (gaussianRemainder_le_liminf_sphericalRemainder_of_Q_le_liminf
        d hd N hN x P u hu (hsharp u hu)) (w u)).trans hmul
  have hFatouRaw : (∫⁻ u in Set.Ioi (0 : ℝ), w u * gaussianRemainder d P u) ≤
      atTop.liminf (fun n : ℕ => ∫⁻ u in Set.Ioi (0 : ℝ), w u *
        ENNReal.ofReal (sphericalGaussianRemainder d (N n) (x n).val u)) :=
    (setLIntegral_mono' measurableSet_Ioi hpoint).trans (lintegral_liminf_le hmeas)
  exact hFatouRaw


theorem logSphericalMass_profile_bound (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    (x : Fin N → Sphere d) (hfin : logSphericalMass d N x ≠ ∞) :
    sphericalGaussianPairProfile d N x 1 ≤
      (logSphericalMass d N x).toReal / sphericalProfileWeightMass 0 + B d (1 / 2) := by
  let f : ℝ → ℝ := fun u => u⁻¹ * sphericalGaussianRemainder d N x u
  have hm : Measurable f := measurable_id.inv.mul
    ((measurable_sphericalGaussianPairProfile d N x).sub
      (((measurable_sphericalGaussianBackground d N hd).sub measurable_const).max measurable_const))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu =>
      mul_nonneg (inv_nonneg.mpr hu.le) (sphericalGaussianRemainder_nonneg d N hd hN x u hu.le))
  have heq : (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (f u)) = logSphericalMass d N x :=
    setLIntegral_congr_fun measurableSet_Ioi
      (fun u hu => ENNReal.ofReal_mul (inv_nonneg.mpr hu.le))
  have hi : IntegrableOn f (Set.Ioi 0) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr
      (heq.trans_lt (lt_top_iff_ne_top.mpr hfin))⟩
  have hreal : (∫ u in Set.Ioi (0 : ℝ), f u) = (logSphericalMass d N x).toReal :=
    (integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable).trans
      (congrArg ENNReal.toReal heq)
  rw [← hreal]
  have hpow : ∀ u : ℝ, u ^ ((0 : ℝ) / 2 - 1) = u⁻¹ := by
    intro u
    simp only [zero_div, zero_sub, Real.rpow_neg_one]
  have hstd : IntegrableOn (fun u : ℝ =>
      u ^ ((0 : ℝ) / 2 - 1) * sphericalGaussianRemainder d N x u) (Set.Ioi 0) := by
    simpa only [hpow] using hi
  simpa only [hpow, f] using sphericalGaussianPairProfile_one_le_remainder_integral
    d N hd hN 0 x hstd

theorem logSphericalMass_ball_second_moment_bound
    (d : ℕ) (hd : 2 ≤ d) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n))
    (henergy : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n in atTop, logSphericalMass d (N n) (x n).val ≤ L)
    (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n,
      (∫⁻ μ, (μ.val (Metric.closedBall (0 : Rd d) T)) ^ 2
        ∂(sphereLocalCountingProbability d (N n) (sphericalRadius d (N n)) (x n).val).toMeasure) ≤ C := by
  obtain ⟨L, hL, hbound⟩ := henergy
  apply exists_sphereLocalCountingProbability_ball_second_moment_bound d hd N
    (fun n => (x n).val) hN 1 (L.toReal / sphericalProfileWeightMass 0 + B d (1 / 2))
    zero_le_one _ T hT
  filter_upwards [hN.eventually_gt_atTop 0, hbound] with n hn hb
  exact (logSphericalMass_profile_bound d (N n) hd hn (x n).val
    (ne_top_of_le_ne_top hL hb)).trans
    (add_le_add_left (div_le_div_of_nonneg_right (ENNReal.toReal_mono hL hb)
      (sphericalProfileWeightMass_pos 0).le) _)

theorem logSphericalMass_tail_bound (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    (x : Fin N → Sphere d) :
    (∫⁻ u in Set.Ioi Real.pi, ENNReal.ofReal (u ^ ((0 : ℝ) / 2 - 1)) *
      ENNReal.ofReal (sphericalGaussianPairProfile d N x u)) ≤ logSphericalMass d N x := by
  calc
    _ = ∫⁻ u in Set.Ioi Real.pi, ENNReal.ofReal u⁻¹ *
        ENNReal.ofReal (sphericalGaussianRemainder d N x u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [zero_div, zero_sub, Real.rpow_neg_one,
        sphericalGaussianPairProfile_eq_remainder_of_pi_le d N hd hN x u hu.le]
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set volume
      (fun _ hu => Real.pi_pos.trans hu)) le_rfl

theorem sphereLocalCountingProbability_limit_ae_simple_of_log_mass_bound
    (d : ℕ) (hd : 2 ≤ d)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n))
    (henergy : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, logSphericalMass d (N n) (x n).val ≤ L)
    (Q : ProbabilityMeasure (CountingConfiguration d))
    (hQ : Tendsto
      (fun n => sphereLocalCountingProbability d (N n)
        (sphericalRadius d (N n)) (x n).val) atTop (𝓝 Q)) :
    (∀ᵐ μ ∂Q.toMeasure, IsSimpleConfiguration d μ.val) ∧
      (∀ᵐ μ ∂Q.toMeasure.map
        (fun ν : CountingConfiguration d => ν.val), IsSimpleConfiguration d μ) := by
  let P : ℕ → ProbabilityMeasure (CountingConfiguration d) := fun n =>
    sphereLocalCountingProbability d (N n) (sphericalRadius d (N n)) (x n).val
  let s : ℝ := 0
  have hball : ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n : ℕ, (∫⁻ μ, (μ.val (Metric.closedBall (0 : Rd d) T)) ^ 2
        ∂(P n).toMeasure) ≤ C :=
    fun T hT => logSphericalMass_ball_second_moment_bound d hd N hN x henergy T hT
  have hsecondQ : ∀ m : ℕ,
      (∫⁻ μ, (μ.val (Metric.closedBall (0 : Rd d) (m : ℝ))) ^ 2 ∂Q.toMeasure) < ∞ :=
    fun m => countingLaw_limit_local_second_moments d P Q hQ hball
      (Metric.closedBall (0 : Rd d) (m : ℝ)) measurableSet_closedBall
      (isCompact_closedBall (0 : Rd d) (m : ℝ)).isBounded
  obtain ⟨D, hD, hmass⟩ := henergy
  have htail : ∀ᶠ n : ℕ in atTop,
      (∫⁻ u in Set.Ioi Real.pi, ENNReal.ofReal (u ^ (s / 2 - 1)) *
        ENNReal.ofReal (sphericalGaussianPairProfile d (N n) (x n).val u)) ≤ D := by
    filter_upwards [hN.eventually_gt_atTop 0, hmass] with n hn hm
    exact (logSphericalMass_tail_bound d (N n) hd hn (x n).val).trans hm
  let g : ℕ → ℝ → ℝ≥0∞ := fun n u =>
    ENNReal.ofReal (sphericalGaussianPairProfile d (N n) (x n).val u)
  have hg : ∀ n : ℕ, Measurable (g n) := fun n =>
    (measurable_sphericalGaussianPairProfile d (N n) (x n).val).ennreal_ofReal
  have hfinite : ∀ χ : C_c(Rd d × Rd d, ℝ), (∀ p, 0 ≤ χ p) →
      (∫⁻ u in Set.Ioi Real.pi, ENNReal.ofReal (u ^ (s / 2 - 1)) *
        ∫⁻ p, ENNReal.ofReal (χ p) *
          ENNReal.ofReal (Real.exp (-u * ‖p.2 - p.1‖ ^ (2 : ℕ)))
          ∂expectedFactorialMeasure d Q.toMeasure hsecondQ) < ∞ := by
    intro χ hχ
    obtain ⟨R, hR⟩ := ((χ.hasCompactSupport.image continuous_fst).union
      (χ.hasCompactSupport.image continuous_snd)).isBounded.exists_norm_le
    let T : ℝ := max 1 R
    have hT : 0 < T := zero_lt_one.trans_le (le_max_left 1 R)
    have hsupport : tsupport χ ⊆ Metric.closedBall (0 : Rd d) T ×ˢ
        Metric.closedBall (0 : Rd d) T := fun p hp =>
      ⟨Metric.mem_closedBall.mpr ((dist_zero_right p.1).trans_le
          ((hR p.1 (Or.inl ⟨p, hp, rfl⟩)).trans (le_max_right 1 R))),
        Metric.mem_closedBall.mpr ((dist_zero_right p.2).trans_le
          ((hR p.2 (Or.inr ⟨p, hp, rfl⟩)).trans (le_max_right 1 R)))⟩
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * ‖χ.toBoundedContinuousFunction‖) *
      ENNReal.ofReal (omega d * Problem1.capConstant d * T ^ d)
    have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hcomparison : ∀ u ∈ Set.Ioi Real.pi, ∀ᶠ n : ℕ in atTop,
        (∫⁻ μ, ENNReal.ofReal
          (countingFactorialIntegral d μ (compactGaussianFactorialTest d χ u))
          ∂(P n).toMeasure) ≤ C * g n u :=
      fun u _ => eventually_compactGaussianFactorial_mean_le_capConstant
        d hd N hN (fun n => (x n).val) χ u T hT hsupport
    exact (localizedGaussianTail_le_of_eventual_profile_bound
      d P Q hQ hsecondQ χ hχ s Real.pi g hg C D hC hcomparison htail).trans_lt
        (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC hD))
  have hdiag := expectedFactorialMeasure_diagonal_zero_of_nonneg_gaussian_tail_finite
    d Q.toMeasure hsecondQ s Real.pi le_rfl Real.pi_pos hfinite
  exact ⟨ae_isSimpleConfiguration_of_expectedFactorialMeasure_diagonal_zero
      d Q.toMeasure hsecondQ hdiag,
    ae_isSimpleConfiguration_map_val_of_expectedFactorialMeasure_diagonal_zero
      d Q.toMeasure hsecondQ hdiag⟩


theorem sphereLocalCountingProbability_limit_admissible_of_log_mass_bound
    (d : ℕ) (hd : 2 ≤ d)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n))
    (henergy : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, logSphericalMass d (N n) (x n).val ≤ L)
    (Q : ProbabilityMeasure (CountingConfiguration d))
    (hQ : Tendsto
      (fun n => sphereLocalCountingProbability d (N n)
        (sphericalRadius d (N n)) (x n).val) atTop (𝓝 Q)) :
    Admissible d (Q.toMeasure.map Subtype.val) := by
  let P : ℕ → ProbabilityMeasure (CountingConfiguration d) := fun n =>
    sphereLocalCountingProbability d (N n) (sphericalRadius d (N n)) (x n).val
  have hball : ∀ T : ℝ, 0 < T → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n : ℕ, (∫⁻ μ, (μ.val (Metric.closedBall (0 : Rd d) T)) ^ 2
        ∂(P n).toMeasure) ≤ C :=
    fun T hT => logSphericalMass_ball_second_moment_bound d hd N hN x henergy T hT
  have hsimple := sphereLocalCountingProbability_limit_ae_simple_of_log_mass_bound
    d hd N hN x henergy Q hQ
  have hstationary := sphereLocalCountingProbability_limit_stationary
    d hd N hN (fun n => (x n).val) Q hQ
  have hmean := sphereLocalCountingProbability_limit_mean_eq_volume_unconditional
    d hd N hN (fun n => (x n).val) Q hQ hball
  have hsecond := countingLaw_limit_ambient_local_second_moments d P Q hQ hball
  exact ⟨Measure.isProbabilityMeasure_map
      (μ := Q.toMeasure) measurable_subtype_coe.aemeasurable,
    hsimple.2, hstationary,
    fun D hD _ => (Measure.join_apply hD).symm.trans
      (congrArg (fun ν : Measure (Rd d) => ν D) hmean), hsecond⟩

/-- Bounded logarithmic masses yield an actual subsequence with admissible limit. -/
theorem exists_sphereLocalCountingProbability_admissible_limit_of_log_mass_bound
    (d : ℕ) (hd : 2 ≤ d)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n))
    (henergy : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n : ℕ in atTop, logSphericalMass d (N n) (x n).val ≤ L) :
    ∃ (Q : ProbabilityMeasure (CountingConfiguration d)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto ((fun n => sphereLocalCountingProbability d (N n)
        (sphericalRadius d (N n)) (x n).val) ∘ φ) atTop (𝓝 Q) ∧
      Admissible d (Q.toMeasure.map Subtype.val) := by
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_sphereLocalCountingProbability_tendsto_subseq
    d hd N (fun n => (x n).val)
  refine ⟨Q, φ, hφ, hQ, ?_⟩
  obtain ⟨L, hfin, hL⟩ := henergy
  apply sphereLocalCountingProbability_limit_admissible_of_log_mass_bound
    d hd (N ∘ φ) (hN.comp hφ.tendsto_atTop)
    (fun n => x (φ n)) ⟨L, hfin, hφ.tendsto_atTop.eventually hL⟩ Q
  exact hQ


/-- Sharp lower bound on an actual local limit with bounded logarithmic energy. -/
theorem logStationaryMass_le_liminf_of_weak_limit
    (d : ℕ) (hd : 2 ≤ d)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n))
    (henergy : ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ᶠ n in atTop, logSphericalMass d (N n) (x n).val ≤ L)
    (Q : ProbabilityMeasure (CountingConfiguration d))
    (hQ : Tendsto (fun n => sphereLocalCountingProbability d (N n)
      (sphericalRadius d (N n)) (x n).val) atTop (𝓝 Q)) :
    logStationaryMass d (Q.toMeasure.map Subtype.val) ≤
      atTop.liminf (fun n => logSphericalMass d (N n) (x n).val) := by
  obtain ⟨χ, hχ, hχmass⟩ := Riesz.Stationary.exists_nonneg_normalized_compact_anchor d
  apply logStationaryMass_le_liminf_of_profile d hd N hN x
  intro u _hu
  exact Q_actual_spherical_limit_le_profile_liminf_of_simple d hd N hN
    (fun n => (x n).val) Q hQ (logSphericalMass_ball_second_moment_bound d hd N hN x henergy)
    (sphereLocalCountingProbability_limit_ae_simple_of_log_mass_bound d hd N hN x henergy Q hQ).1
    χ hχ hχmass u


/-- The endpoint stationary infimum, in units before adding the scalar reference. -/
def logStationaryInf (d : ℕ) : ℝ≥0∞ :=
  sInf {a | ∃ P : ConfigurationLaw d, Admissible d P ∧ a = logStationaryMass d P}

/-- The exact finite spherical infimum of the same positive Gaussian term. -/
def logSphericalInf (d N : ℕ) : ℝ≥0∞ :=
  ⨅ x : SphereConfiguration d N, logSphericalMass d N x.val

theorem logStationaryInf_le_threshold
    (d : ℕ) (hd : 2 ≤ d) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (x : ∀ n, SphereConfiguration d (N n)) (L : ℝ≥0∞) (hL : L ≠ ∞)
    (hb : ∀ᶠ n in atTop, logSphericalMass d (N n) (x n).val ≤ L) :
    logStationaryInf d ≤ L := by
  obtain ⟨Q, φ, hφ, hQ, hadm⟩ :=
    exists_sphereLocalCountingProbability_admissible_limit_of_log_mass_bound
      d hd N hN x ⟨L, hL, hb⟩
  have h := logStationaryMass_le_liminf_of_weak_limit d hd (N ∘ φ)
    (hN.comp hφ.tendsto_atTop) (fun j => x (φ j)) ⟨L, hL, hφ.tendsto_atTop.eventually hb⟩ Q hQ
  exact (sInf_le (show logStationaryMass d (Q.toMeasure.map Subtype.val) ∈
    {a | ∃ P : ConfigurationLaw d, Admissible d P ∧ a = logStationaryMass d P} from
    ⟨_, hadm, rfl⟩)).trans <| h.trans
      (Filter.liminf_le_of_frequently_le' (hφ.tendsto_atTop.eventually hb).frequently)

/-- Unconditional sharp lower bound for the optimal logarithmic Gaussian mass. -/
theorem logStationaryInf_le_liminf_logSphericalInf (d : ℕ) (hd : 2 ≤ d) :
    logStationaryInf d ≤ atTop.liminf (logSphericalInf d) := by
  by_contra! h
  obtain ⟨L, hlow, hhigh⟩ := exists_between h
  have hfreq : ∃ᶠ n in atTop, logSphericalInf d n < L := frequently_lt_of_liminf_lt (h := hlow)
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop hfreq
  have exists_config (n : ℕ) :
      ∃ x : SphereConfiguration d (φ n), logSphericalMass d (φ n) x.val < L :=
    iInf_lt_iff.mp (hb n)
  choose x hx using exists_config
  exact hhigh.not_ge (logStationaryInf_le_threshold d hd φ hφ.tendsto_atTop x L
    (ne_top_of_lt hhigh) (Eventually.of_forall (fun n => (hx n).le)))


/-- The same balanced unit-cell law controls both ends of the logarithmic Mellin integral. -/
theorem logStationaryMass_unitGrid_lt_top (d : ℕ) (hd : 2 ≤ d)
    (Qcell : Measure (Fin (1 ^ d) → Rd d))
    (hQ : Riesz.Negative.TupleBalancedAdmissible d 1 Qcell) :
    logStationaryMass d (Riesz.Stationary.randomShiftGridLaw d 1 Qcell) < ∞ := by
  let P := Riesz.Stationary.randomShiftGridLaw d 1 Qcell
  let f := fun u : ℝ => ENNReal.ofReal u⁻¹ * gaussianRemainder d P u
  let g := fun (s u : ℝ) => ENNReal.ofReal (u ^ (s / 2 - 1)) * gaussianRemainder d P u
  have hneg : (∫⁻ u in Set.Ioi (0 : ℝ), g (-1) u) < ∞ := by
    have hmajor := Riesz.Stationary.Q_randomShiftGridLaw_weighted_covariance_lintegral
      d 1 (by omega) Nat.zero_lt_one 1 zero_lt_one one_lt_two Qcell hQ
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono (fun u hu => ?_))).trans_lt
      (hmajor.trans_lt ENNReal.ofReal_lt_top)
    exact mul_le_mul_right (Riesz.Stationary.gaussianRemainder_le_covariance_of_Q_ne_top
      d _ u (Riesz.Stationary.Q_randomShiftGridLaw_ne_top d 1 Nat.zero_lt_one Qcell hQ u hu)) _
  have hpos : (∫⁻ u in Set.Ioi (0 : ℝ), g 1 u) < ∞ :=
    (Riesz.Stationary.gaussianRemainder_unitGrid_lintegral d 1 zero_lt_one
      (by exact_mod_cast (show 1 < d by omega)) Qcell hQ).trans_lt ENNReal.ofReal_lt_top
  have hleft : (∫⁻ u in Set.Ioc (0 : ℝ) 1, f u) ≤ ∫⁻ u in Set.Ioi (0 : ℝ), g (-1) u := by
    refine (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_)).trans
      (lintegral_mono_set (show Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0 from fun _ hu => hu.1))
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hu.1 hu.2 (by norm_num)
  have hright : (∫⁻ u in Set.Ioi (1 : ℝ), f u) ≤ ∫⁻ u in Set.Ioi (0 : ℝ), g 1 u := by
    refine (setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)).trans
      (lintegral_mono_set (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from fun u (hu : (1 : ℝ) < u) => lt_trans (show (0 : ℝ) < 1 by norm_num) hu))
    apply mul_le_mul_left (ENNReal.ofReal_le_ofReal _) _
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num)
  change (∫⁻ u in Set.Ioi (0 : ℝ), f u) < ∞
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one)]
  exact (lintegral_union_le f _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hleft.trans_lt hneg, hright.trans_lt hpos⟩)

/-- A finite logarithmic stationary competitor in every dimension of the theorem. -/
theorem logStationaryInf_lt_top (d : ℕ) (hd : 2 ≤ d) : logStationaryInf d < ∞ := by
  obtain ⟨Pcell, hPcell⟩ := Riesz.Negative.exists_balanced_law d 1 (by omega) Nat.zero_lt_one
  obtain ⟨Qcell, hQcell, _, hgrid⟩ := Riesz.Stationary.exists_admissible_grid_law_of_balanced
    d 1 Nat.zero_lt_one Pcell hPcell
  have hle : logStationaryInf d ≤
      logStationaryMass d (Riesz.Stationary.randomShiftGridLaw d 1 Qcell) :=
    sInf_le ⟨_, hgrid, rfl⟩
  exact hle.trans_lt (logStationaryMass_unitGrid_lt_top d hd Qcell hQcell)

end Riesz.Asymptotics
