import Riesz.Logarithmic.Reverse
import Riesz.Logarithmic.NeutralTail
import Riesz.Logarithmic.RepairFallback

noncomputable section
open Filter MeasureTheory Set RieszShowcase Riesz.Asymptotics Riesz.Stationary Riesz.Negative Riesz.Configuration
open scoped ENNReal Topology Classical CompactlySupported ContDiff

namespace SphericalRiesz.LogCube
open SphericalRiesz.Localization
theorem logCubeDiscrepancy_eq_compact
    (d m : ℕ) (φ : C_c(Rd d, ℝ)) (hφ : ∀ x, 0 ≤ φ x)
    (hs : tsupport φ ⊆ cube d (m : ℝ)) (η : CountingConfiguration d) :
    cubeCutoffDiscrepancy d m φ η.val =
      (∫ x, φ x ∂η.val) - ∫ x, φ x ∂volume := by
  have hC := measurableSet_cube d (m : ℝ)
  have hsφ : Function.support (φ : Rd d → ℝ) ⊆ cube d (m : ℝ) :=
    (subset_tsupport φ).trans hs
  have hsNN : Function.support (fun x => ENNReal.ofReal (φ x)) ⊆ cube d (m : ℝ) := by
    intro x hx
    apply hsφ
    intro hzero
    exact hx (by simp only [hzero, ENNReal.ofReal_zero])
  rw [cubeCutoffDiscrepancy, cubeCutoffMass, ← lintegral_indicator hC,
    Set.indicator_eq_self.mpr hsNN,
    ← ofReal_integral_eq_lintegral_ofReal φ.integrable (Eventually.of_forall hφ),
    ENNReal.toReal_ofReal (integral_nonneg hφ), ← integral_indicator hC,
    Set.indicator_eq_self.mpr hsφ]

theorem logScaledCompactWindow_tsupport_subset_cube
    (d : ℕ) (ψ : C_c(Rd d, ℝ)) (hs : tsupport ψ ⊆ cube d 1)
    (L : ℝ) (hL : 0 < L) :
    tsupport (angularScaledCompactWindow d ψ L hL) ⊆ cube d L := by
  let K : Set (Rd d) := (fun x : Rd d => L • x) '' tsupport ψ
  have hK : IsCompact K := ψ.hasCompactSupport.image (continuous_const_smul L)
  have hsK : Function.support (angularScaledCompactWindow d ψ L hL : Rd d → ℝ) ⊆ K := by
    intro x hx
    refine ⟨L⁻¹ • x, subset_tsupport ψ (show ψ (L⁻¹ • x) ≠ 0 from hx), ?_⟩
    simp only [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hts : tsupport (angularScaledCompactWindow d ψ L hL) ⊆ K :=
    closure_minimal hsK hK.isClosed
  apply hts.trans
  rintro x ⟨y,hy,rfl⟩
  intro i
  obtain ⟨hy0,hy1⟩ := hs hy i
  change 0 ≤ L*y i ∧ L*y i < L
  refine ⟨mul_nonneg hL.le hy0, ?_⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left hy1 hL

/-- Variance used by the rounded good event is the spectral localization variance. -/
theorem repair_variance_eq_window (d m : ℕ) (hm : 0 < m) (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ : C_c(Rd d,ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hs : tsupport χ ⊆ cube d 1) :
    let φ := angularScaledCompactWindow d χ (m:ℝ) (Nat.cast_pos.mpr hm)
    Integrable (fun μ => (cubeCutoffDiscrepancy d m φ μ)^2) P ∧
      (∫ μ, (cubeCutoffDiscrepancy d m φ μ)^2 ∂P) = logWindowVariance d P χ m := by
  dsimp only
  let φ := angularScaledCompactWindow d χ (m:ℝ) (Nat.cast_pos.mpr hm)
  let D := logWindowDiscrepancy d χ (m:ℝ)
  have hi := integrable_logWindowDiscrepancy_sq d P hP χ (m:ℝ) (Nat.cast_pos.mpr hm)
  have hmap : MeasurePreserving (countingOfSimple d) P (countingLawOfSimple d P) :=
    ⟨measurable_countingOfSimple d, rfl⟩
  have he : (fun μ => (D (countingOfSimple d μ))^2) =ᵐ[P]
      (fun μ => (cubeCutoffDiscrepancy d m φ μ)^2) := by
    filter_upwards [hP.2.1] with μ hμ
    have hdis := logCubeDiscrepancy_eq_compact d m φ
      (angularScaledCompactWindow_nonneg d χ hχ _ _)
      (logScaledCompactWindow_tsupport_subset_cube d χ hs _ _) (countingOfSimple d μ)
    rw [countingOfSimple_val d μ hμ] at hdis
    simp only [D, logWindowDiscrepancy, countingOfSimple_val d μ hμ]
    change ((∫ x, φ x ∂μ)-(∫ x, φ x ∂volume))^2 = _
    exact
      congrArg (fun r:ℝ => r^2) hdis.symm
  exact ⟨(hmap.integrable_comp_of_integrable hi).congr he,
    (integral_congr_ae he).symm.trans (integral_map hmap.measurable.aemeasurable hi.aestronglyMeasurable).symm⟩

/-- Dyadic side lengths compatible with every fixed microscopic dyadic size. -/
theorem exists_repair_scales (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ : C_c(Rd d,ℝ))
    (hχ : ContDiff ℝ ∞ χ) (r : ℕ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ i, r ≤ j i) ∧
      Tendsto (fun i => logWindowVariance d P χ ((2:ℝ)^j i) / ((2:ℝ)^j i)^d) atTop (𝓝 0) ∧
      Tendsto (fun i => logWindowVariance d P χ ((2:ℝ)^j i) * Real.log ((2:ℝ)^j i) / ((2:ℝ)^j i)^d)
        atTop (𝓝 0) := by
  obtain ⟨hv, j, hj, hlog⟩ := logWindowVariance_dyadic d hd P hP hW χ hχ
  have hshift : StrictMono (fun i : ℕ => i+r) := fun _ _ hi => Nat.add_lt_add_right hi r
  exact ⟨fun i => j (i+r), hj.comp hshift,
    fun i => (Nat.le_add_left _ _).trans (hj.id_le _),
    hv.comp (hj.tendsto_atTop.comp hshift.tendsto_atTop), hlog.comp hshift.tendsto_atTop⟩

/-- The exceptional mass used in the corrected cube mixture. -/
def repairResidualFraction (d m k : ℕ) (R : ℝ) (χ h : Rd d → ℝ) (δ H : ℝ)
    (P : ConfigurationLaw d) : ℝ :=
  let G := cubeRepairGoodEvent d m χ δ H
  let V := (m:ℝ)^d
  let ε := H * |∫ μ in G, cubeCutoffDiscrepancy d m χ μ ∂P| / V
  let θ := (1 + ENNReal.ofReal ε)⁻¹
  let ν := cubeGoodRoundedMean d m k R χ h δ H P
  let η := volume.restrict (cube d (m:ℝ)) - θ • ν
  (η univ * ((m^d:ℕ):ℝ≥0∞)⁻¹).toReal

/-- The actual bad mixture and the variance correction are simultaneously negligible on a
cofinal family of cell sizes compatible with the prescribed rounding scale. -/
theorem actual_repair_errors_vanish (d : ℕ) (hd : 2 ≤ d) (r : ℕ)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d,ℝ)) (δ H : ℝ) (hsm : ContDiff ℝ ∞ χ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hH : 0 < H)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1-δ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ H)
    (hmass : (∫ x, h x) = 1) (hχs : tsupport χ ⊆ cube d 1) (hhs : tsupport h ⊆ cube d 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ n, r ≤ j n) ∧
      let m := fun n => (2:ℕ)^j n
      let L := fun n => (m n:ℝ)
      let V := fun n => (L n)^d
      let φ := fun n (x : Rd d) => χ ((L n)⁻¹ • x)
      let ψ := fun n (x : Rd d) => (V n)⁻¹ * h ((L n)⁻¹ • x)
      let p := fun n => repairResidualFraction d (m n) (j n-r) ((2:ℝ)^r) (φ n) (ψ n) δ H P
      let M := fun n => ∫ μ, (cubeCutoffDiscrepancy d (m n) (φ n) μ)^2 ∂P
      Tendsto (fun n => M n / V n) atTop (𝓝 0) ∧
      Tendsto (fun n => M n / (V n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => p n * fallbackCost d (m n) (p n) / V n) atTop (𝓝 0) := by
  obtain ⟨j,hj,hr,hvar,hlog⟩ := exists_repair_scales d hd P hP hW χ hsm r
  refine ⟨j,hj,hr,?_⟩
  intro m L V φ ψ p M
  have hm (n) : 0 < m n := pow_pos (by decide) _
  have hpos (n) : 0 < L n := Nat.cast_pos.mpr (hm n)
  have hvp (n) : 0 < V n := pow_pos (hpos n) _
  have hL (n) : L n = (2:ℝ)^j n := by simp [L,m]
  have hM (n) : Integrable (fun μ => (cubeCutoffDiscrepancy d (m n) (φ n) μ)^2) P ∧
      M n = logWindowVariance d P χ (L n) :=
    repair_variance_eq_window d (m n) (hm n) P hP χ (fun x => (hχ x).1) hχs
  have hvar' : Tendsto (fun n => M n / V n) atTop (𝓝 0) := by
    simpa only [V, (hM _).2, hL] using (show Tendsto (fun n => logWindowVariance d P χ (L n) /
      (L n)^d) atTop (𝓝 0) by simpa only [hL] using hvar)
  have hlog' : Tendsto (fun n => M n * Real.log (m n) / (m n : ℝ)^d) atTop (𝓝 0) := by
    change Tendsto (fun n => M n * Real.log (L n) / (L n)^d) atTop (𝓝 0)
    simpa only [(hM _).2, hL] using hlog
  have hs (n) : L n = (2:ℝ)^(j n-r)*(2:ℝ)^r := by
    rw [hL, ← pow_add, Nat.sub_add_cancel (hr n)]
  have hp (n) : p n ≤ (2*H^2/δ+4*H^2/δ^2)*M n/(V n)^2 :=
    (cubeGoodResidualWeight_eq_and_bound d (m n) (j n-r) hd ((2:ℝ)^r) (by positivity)
      (hs n) (φ n) (ψ n) δ H (cubeRepairInputHypotheses_scaled d (m n) (hm n) χ h δ H
      hδ hδ1 hH hχ hh hmass hhs) P hP (hM n).1).2
  have hV1 (n) : 1 ≤ V n := one_le_pow₀ (by change (1:ℝ) ≤ (m n:ℝ); exact_mod_cast (hm n))
  have hM0 (n) : 0 ≤ M n := integral_nonneg fun _ => sq_nonneg _
  refine ⟨hvar', squeeze_zero (fun n => div_nonneg (hM0 n) (sq_nonneg _)) (fun n => ?_) hvar', ?_⟩
  · exact div_le_div_of_nonneg_left (hM0 n) (hvp n)
      (by nlinarith [hV1 n, sq_nonneg (V n-1)])
  · exact fallbackCost_div_volume_tendsto d m M p _ hm (fun _ => ENNReal.toReal_nonneg) hp hvar' hlog'

end SphericalRiesz.LogCube
