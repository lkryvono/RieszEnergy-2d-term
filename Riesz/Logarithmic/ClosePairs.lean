import Riesz.Logarithmic.Stationary
import Riesz.Stationary.PositiveWindowConvergence

/-! High-frequency logarithmic estimates for an admissible stationary point process. -/

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Geometry Riesz.Asymptotics
open scoped ENNReal Topology Classical CompactlySupported

namespace Riesz.Stationary

theorem logTailQ_lintegral_ne_top
    (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hW : logStationaryMass d P ≠ ∞) :
    (∫⁻ u in Set.Ioi (1:ℝ), positiveTailWeight 0 u * Q d P u) ≠ ∞ := by
  have hr : (∫⁻ u in Set.Ioi (1:ℝ), positiveTailWeight 0 u * gaussianRemainder d P u) ≠ ∞ :=
    ne_top_of_le_ne_top
      (show (∫⁻ u in Set.Ioi (0:ℝ), positiveTailWeight 0 u * gaussianRemainder d P u) ≠ ∞ from by
        simpa only [positiveTailWeight, zero_div, zero_sub, Real.rpow_neg_one, logStationaryMass] using hW)
      (lintegral_mono_set (show Set.Ioi (1:ℝ) ⊆ Set.Ioi 0 from fun _ hu =>
        lt_trans (show (0:ℝ) < 1 from zero_lt_one) hu))
  have hb := positiveTailBackground_lintegral_ne_top d 0 (Nat.cast_pos.mpr hd)
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hr, hb⟩)
  rw [← lintegral_add_right _ (measurable_positiveTailBackground d 0)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simpa only [mul_add] using mul_le_mul_right
    (Q_le_gaussianRemainder_add_B d P u (zero_lt_one.trans hu)) (positiveTailWeight 0 u)

theorem logHighU_windows_ne_top
    (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : logStationaryMass d P ≠ ∞)
    (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (L : ℝ) (hL : 0 < L) :
    originalPositiveHighUFactorialWindow d 0 P χ L ≠ ∞ ∧
      positiveHighUBackgroundWindow d 0 χ L ≠ ∞ := by
  constructor
  · rw [originalPositiveHighUFactorialWindow_eq_overlap d 0 P hP χ hχ L hL]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((positiveTailFactorial_mass_eq d 0 P hP).trans_ne
          (logTailQ_lintegral_ne_top d hd P hW)))
      (weightedGaussian_overlap_lintegral_le d 0
        (originalAdmissibleFactorialMeasure d P hP)
        (volume.restrict (Set.Ioi 1)) χ hχ L)
  · rw [positiveHighUBackgroundWindow_eq_overlap d 0 χ hχ L hL]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((positiveTailBackground_mass_eq d 0).trans_ne
          (positiveTailBackground_lintegral_ne_top d 0 (Nat.cast_pos.mpr hd))))
      (weightedGaussian_overlap_lintegral_le d 0
        ((volume : Measure (Rd d)).prod volume)
        (volume.restrict (Set.Ioi 1)) χ hχ L)

theorem logHighU_centered_window_tendsto
    (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : logStationaryMass d P ≠ ∞)
    (χ : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hLinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => (originalPositiveHighUFactorialWindow d 0 P χ (L n)).toReal -
        (positiveHighUBackgroundWindow d 0 χ (L n)).toReal) atTop
      (𝓝 (compactAnchorSquareMass d χ *
        ((∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * Q d P u).toReal -
          (∫⁻ u in Set.Ioi (1 : ℝ),
            positiveTailWeight 0 u * ENNReal.ofReal (B d u)).toReal))) := by
  have hA0 := weightedGaussian_overlap_lintegral_toReal_tendsto d 0
    (originalAdmissibleFactorialMeasure d P hP) (volume.restrict (Set.Ioi 1))
    ((positiveTailFactorial_mass_eq d 0 P hP).trans_ne
      (logTailQ_lintegral_ne_top d hd P hW)) χ hχ L hLinv
  have hA : Tendsto (fun n => (originalPositiveHighUFactorialWindow d 0 P χ (L n)).toReal)
      atTop (𝓝 (compactAnchorSquareMass d χ *
        (∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * Q d P u).toReal)) := by
    simpa only [positiveTailFactorial_mass_eq] using hA0.congr (fun n =>
      congrArg ENNReal.toReal
        (originalPositiveHighUFactorialWindow_eq_overlap d 0 P hP χ hχ (L n) (hL n)).symm)
  have hB0 := weightedGaussian_overlap_lintegral_toReal_tendsto d 0
    ((volume : Measure (Rd d)).prod volume) (volume.restrict (Set.Ioi 1))
    ((positiveTailBackground_mass_eq d 0).trans_ne
      (positiveTailBackground_lintegral_ne_top d 0 (Nat.cast_pos.mpr hd))) χ hχ L hLinv
  have hB : Tendsto (fun n => (positiveHighUBackgroundWindow d 0 χ (L n)).toReal)
      atTop (𝓝 (compactAnchorSquareMass d χ *
        (∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * ENNReal.ofReal (B d u)).toReal)) := by
    simpa only [positiveTailBackground_mass_eq] using hB0.congr (fun n =>
      congrArg ENNReal.toReal
        (positiveHighUBackgroundWindow_eq_overlap d 0 χ hχ (L n) (hL n)).symm)
  simpa only [mul_sub] using hA.sub hB


/-- The high-frequency Gaussian tail controls the positive part of the logarithmic singularity. -/
theorem logClosePair_le_gaussianTail (r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (-Real.log r) ≤ ENNReal.ofReal (Real.exp 1) *
      ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal u⁻¹ *
        ENNReal.ofReal (Real.exp (-u * r ^ 2)) := by
  rcases eq_or_lt_of_le hr with hz | hr
  · simp [← hz]
  by_cases hr1 : 1 ≤ r
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Real.log_nonneg hr1))]
    exact zero_le
  let R := (r^2)⁻¹
  have hrsq : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR : 1 ≤ R := (one_le_inv₀ hrsq).mpr (by nlinarith [lt_of_not_ge hr1])
  have hRI : (∫ u in Set.Ioc (1 : ℝ) R, u⁻¹) = -2 * Real.log r := by
    rw [← intervalIntegral.integral_of_le hR,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR)]
    simp [R, Real.log_pow]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (1 : ℝ) R)] (fun u : ℝ => u⁻¹) :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun u hu =>
      inv_nonneg.mpr ((show (0:ℝ) < 1 from zero_lt_one).trans hu.1).le)
  have hI : IntegrableOn (fun u : ℝ => u⁻¹) (Set.Ioc 1 R) :=
    (continuousOn_id.inv₀ (fun u (hu : u ∈ Set.Icc 1 R) =>
      ne_of_gt ((show (0:ℝ) < 1 from zero_lt_one).trans_le hu.1))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
  have hlt : -Real.log r ≤ -2 * Real.log r := by
    linarith [Real.log_nonpos hr.le (le_of_not_ge hr1)]
  refine (ENNReal.ofReal_le_ofReal hlt).trans ?_
  rw [← hRI, ofReal_integral_eq_lintegral_ofReal hI hnonneg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Ioc (fun u hu => ?_)).trans
    (lintegral_mono_set (show Set.Ioc (1:ℝ) R ⊆ Set.Ioi 1 from fun _ h => h.1))
  have huR : u * r ^ 2 ≤ 1 :=
    (le_div_iff₀ hrsq).mp (by simpa only [one_div, R] using hu.2)
  have hscalar : 1 ≤ Real.exp 1 * Real.exp (-u * r^2) := by
    rw [← Real.exp_add]
    apply (show Real.exp 0 = 1 from Real.exp_zero).symm.trans_le
    apply Real.exp_le_exp.mpr
    linarith
  have henn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-u * r^2)) := by
    simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul (Real.exp_pos _).le] using
      ENNReal.ofReal_le_ofReal hscalar
  simpa only [one_mul, mul_one, mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_left henn (ENNReal.ofReal u⁻¹)


/-- Integrability of the logarithmic close-pair singularity for the actual factorial law,
anchored on the unit cube. This expression also gives its integral against the reduced law. -/
theorem logClosePairs_factorial_lt_top (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : logStationaryMass d P ≠ ∞) :
    (∫⁻ p : Rd d × Rd d, if p.1 ∈ cube d 1 then ENNReal.ofReal (-Real.log ‖p.2-p.1‖) else 0
      ∂originalAdmissibleFactorialMeasure d P hP) < ∞ := by
  let Γ := originalAdmissibleFactorialMeasure d P hP
  let K : ℝ → Rd d × Rd d → ℝ≥0∞ := fun u p => positiveTailWeight 0 u * anchoredGaussianKernel d u p
  have hK : Measurable (Function.uncurry K) :=
    ((measurable_positiveTailWeight 0).comp measurable_fst).mul (measurable_anchoredGaussianKernel_prod d)
  have hpair : ∀ p : Rd d × Rd d, (if p.1 ∈ cube d 1 then ENNReal.ofReal (-Real.log ‖p.2-p.1‖) else 0) ≤
      ENNReal.ofReal (Real.exp 1) * ∫⁻ u in Set.Ioi (1 : ℝ), K u p := by
    intro p
    by_cases hx : p.1 ∈ cube d 1
    · simpa only [hx, if_true, K, positiveTailWeight, zero_div, zero_sub, Real.rpow_neg_one,
        anchoredGaussianKernel, neg_mul] using logClosePair_le_gaussianTail ‖p.2-p.1‖ (norm_nonneg _)
    · simp only [if_neg hx, zero_le]
  have hi : (∫⁻ p, (∫⁻ u in Set.Ioi (1 : ℝ), K u p) ∂Γ) =
      ∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * Q d P u := by
    refine (lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (1:ℝ))) (ν := Γ)
      (f := K) hK.aemeasurable).symm.trans ?_
    apply lintegral_congr
    intro u
    rw [Q_eq_originalAdmissibleFactorialMeasure d P hP u]
    exact lintegral_const_mul _ (measurable_anchoredGaussianKernel d u)
  refine (lintegral_mono (μ := Γ) hpair).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr (logTailQ_lintegral_ne_top d hd P hW))


/-- Translation invariance of the factorial law transports the unit-cube estimate
to any bounded measurable physical window. -/
theorem logClosePairs_window_lt_top (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : logStationaryMass d P ≠ ∞)
    (D : Set (Rd d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D) :
    (∫⁻ p in D ×ˢ D, ENNReal.ofReal (-Real.log ‖p.2 - p.1‖)
      ∂originalAdmissibleFactorialMeasure d P hP) < ∞ := by
  let Γ := originalAdmissibleFactorialMeasure d P hP
  let c : Rd d → ℝ≥0∞ := D.indicator (fun _ => 1)
  let g : Rd d → ℝ≥0∞ := fun z => ENNReal.ofReal (-Real.log ‖z‖)
  have he := lintegral_stationaryPair_window_eq_cube_overlap d Γ
    (originalAdmissibleFactorialMeasure_map_diagAdd_eq_self d P hP) c g
    (measurable_const.indicator hD) ((Real.measurable_log.comp measurable_id.norm).neg.ennreal_ofReal)
  have hc (z : Rd d) : nonnegativeWindowOverlap d c z ≤ volume D := by
    refine (lintegral_mono (fun x => show c x * c (x+z) ≤ c x from ?_)).trans_eq
      (lintegral_indicator_one hD)
    by_cases h : x+z ∈ D <;> simp [c, Set.indicator, h]
  have hbound : (∫⁻ p, c p.1 * c p.2 * g (p.2-p.1) ∂Γ) ≤
      volume D * ∫⁻ p : Rd d × Rd d, (if p.1 ∈ cube d 1 then g (p.2-p.1) else 0) ∂Γ := by
    rw [he, ← lintegral_const_mul' _ _ hb.measure_lt_top.ne]
    apply lintegral_mono
    intro p
    by_cases h : p.1 ∈ cube d 1
    · simp only [Set.indicator_of_mem h, if_pos h, one_mul]
      exact mul_le_mul_left (hc _) _
    · simp only [Set.indicator_of_notMem h, if_neg h, zero_mul, mul_zero, le_refl]
  have hleft : (∫⁻ p in D ×ˢ D, g (p.2-p.1) ∂Γ) =
      ∫⁻ p, c p.1 * c p.2 * g (p.2-p.1) ∂Γ := by
    rw [← lintegral_indicator (hD.prod hD)]
    apply lintegral_congr
    intro p
    by_cases hx : p.1 ∈ D <;> by_cases hy : p.2 ∈ D <;> simp [c, Set.indicator, hx, hy]
  exact hleft.trans_lt <| hbound.trans_lt <| ENNReal.mul_lt_top hb.measure_lt_top
    (logClosePairs_factorial_lt_top d hd P hP hW)

/-- The physical logarithmic pair interaction is absolutely integrable on bounded windows. -/
theorem absLogPairs_window_lt_top (d : ℕ) (hd : 0 < d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : logStationaryMass d P ≠ ∞)
    (D : Set (Rd d)) (hD : MeasurableSet D) (hb : Bornology.IsBounded D) :
    (∫⁻ p in D ×ˢ D, ENNReal.ofReal |Real.log ‖p.2-p.1‖|
      ∂originalAdmissibleFactorialMeasure d P hP) < ∞ := by
  let Γ := originalAdmissibleFactorialMeasure d P hP
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hm : Measurable (fun p : Rd d × Rd d => ENNReal.ofReal (-Real.log ‖p.2-p.1‖)) :=
    (Real.measurable_log.comp (measurable_snd.sub measurable_fst).norm).neg.ennreal_ofReal
  have hDfin : Γ (D ×ˢ D) < ∞ := (hb.prod hb).measure_lt_top
  have hpoint (p : Rd d × Rd d) (hp : p ∈ D ×ˢ D) :
      ENNReal.ofReal |Real.log ‖p.2-p.1‖| ≤
        ENNReal.ofReal (-Real.log ‖p.2-p.1‖) + ENNReal.ofReal (2*R) := by
    rcases le_or_gt (Real.log ‖p.2-p.1‖) 0 with ha | ha
    · rw [abs_of_nonpos ha]
      exact le_self_add
    · rw [abs_of_pos ha, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ha.le), zero_add]
      apply ENNReal.ofReal_le_ofReal
      have hdif := norm_sub_le p.2 p.1
      have hlog := Real.log_le_self (norm_nonneg (p.2-p.1))
      linarith [hR p.1 hp.1, hR p.2 hp.2]
  refine (setLIntegral_mono' (hD.prod hD) hpoint).trans_lt ?_
  rw [lintegral_add_left hm, setLIntegral_const]
  exact ENNReal.add_lt_top.mpr ⟨logClosePairs_window_lt_top d hd P hP hW D hD hb,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin⟩

end Riesz.Stationary
