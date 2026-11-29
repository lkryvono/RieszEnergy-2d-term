import Riesz.Logarithmic.ReverseBudget
import Riesz.Logarithmic.WindowLimit
import Riesz.Logarithmic.WindowFloor
import Riesz.Logarithmic.RepairedEnergy

noncomputable section
open Filter MeasureTheory Set RieszShowcase Riesz.Negative Riesz.Stationary Riesz.Asymptotics Riesz.Configuration
open scoped ENNReal Classical Topology CompactlySupported ContDiff
namespace SphericalRiesz.LogCube
open SphericalRiesz.Localization

set_option maxHeartbeats 800000 in
/-- The complete logarithmic comparison at one fixed smooth cutoff and one
microscopic rounding scale, after sending the localized cube width to infinity. -/
theorem log_fixed_window_budget (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (r : ℕ)
    (χ h : C_c(Rd d,ℝ)) (δ H : ℝ) (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hH : 0 < H)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1-δ) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ H)
    (hmass : (∫ x, h x) = 1) (hχs : tsupport χ ⊆ cube d 1) (hhs : tsupport h ⊆ cube d 1)
    (haχ : (∫ x : Rd d, (χ x)^2) ≤ 1) :
    let a := ∫ x : Rd d, (χ x)^2
    let R := (2:ℝ)^r
    bStar d ≤ a*LogCube.stationaryLogCost d P + roundingCoefficient d*(R*(1-a) + R^(1-(d:ℝ))) := by
  intro a R
  let C := roundingCoefficient d
  obtain ⟨j,hj,hr,herr⟩ := actual_repair_errors_vanish d hd r P hP hW χ h δ H hχsm
    hδ hδ1 hH hχ hh hmass hχs hhs
  let m := fun n => (2:ℕ)^j n
  have hm (n) : 0 < m n := pow_pos (by decide) _
  let L := fun n => (m n:ℝ)
  let V := fun n => (L n)^d
  let φ := fun n (x : Rd d) => χ ((L n)⁻¹ • x)
  let ψ := fun n (x : Rd d) => (V n)⁻¹ * h ((L n)⁻¹ • x)
  let p := fun n => repairResidualFraction d (m n) (j n-r) R (φ n) (ψ n) δ H P
  let M := fun n => ∫ μ, (cubeCutoffDiscrepancy d (m n) (φ n) μ)^2 ∂P
  let J := fun n (μ : Measure (Rd d)) => logWindowCost d χ h (L n) (Nat.cast_pos.mpr (hm n)) (countingOfSimple d μ)
  have hL (n) : L n = (2:ℝ)^j n := by simp [L, m]
  have hjE (n) : J n = dyadicWindowEnergy d χ h (j n) := by
    funext μ
    change logWindowCost d χ h (L n) _ (countingOfSimple d μ) =
      logWindowCost d χ h ((2:ℝ)^j n) _ (countingOfSimple d μ)
    simp only [hL]
  have hcost := dyadicWindowEnergy_limit d hd P hP hW χ h hχsm hhsm (fun x => (hχ x).1)
    (fun x => (hh x).1) hmass
  have hequal : Localization.stationaryLogCost d P = LogCube.stationaryLogCost d P := rfl
  have hmassχ : compactAnchorSquareMass d χ = a := rfl
  rw [hmassχ, hequal] at hcost
  have hlim : Tendsto (fun n => (∫ μ,J n μ ∂P)/V n) atTop
      (𝓝 (a*LogCube.stationaryLogCost d P)) := by
    simpa only [hjE, V, hL, Function.comp_def] using hcost.2.comp hj.tendsto_atTop
  obtain ⟨K,hK,hfloor⟩ := logWindowCost_ambient_floor d hd H hH.le
  let B := K*(2*(2*H^2/δ+4*H^2/δ^2)+2)
  have hχ' (x) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨(hχ x).1,(hχ x).2.trans (sub_le_self _ hδ.le)⟩
  have ha : a ≤ 1 := haχ
  have hb (n : ℕ) : bLog d (m n) / V n ≤ (∫ μ, J n μ ∂P)/V n + B*(M n/(V n)^2) +
      C*(R*(1-a+(2*H/δ)*(M n/(V n)^2))+R^(1-(d:ℝ))) + p n * fallbackCost d (m n) (p n) / V n := by
    have hlp : 0 < L n := Nat.cast_pos.mpr (hm n)
    have hsize : L n = (2:ℝ)^(j n-r)*R := by
      rw [hL]; dsimp only [R]; rw [← pow_add, Nat.sub_add_cancel (hr n)]
    have hi := cubeRepairInputHypotheses_scaled d (m n) (hm n) χ h δ H hδ hδ1 hH hχ hh hmass hhs
    have hφ : tsupport (φ n) ⊆ cube d (L n) := logScaledCompactWindow_tsupport_subset_cube d χ hχs (L n) hlp
    have hψ : tsupport (ψ n) ⊆ cube d (L n) :=
      (tsupport_smul_subset_right (fun _ : Rd d => (V n)⁻¹) (fun x => h ((L n)⁻¹ • x))).trans
        (logScaledCompactWindow_tsupport_subset_cube d h hhs (L n) hlp)
    exact finite_log_repair_budget d (m n) (j n-r) hd R (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
      hsize (φ n) (ψ n) δ H hi P hP
      (repair_variance_eq_window d (m n) (hm n) P hP χ (fun x => (hχ x).1) hχs).1
      (J n) (hjE n ▸ hcost.1 (j n))
      (repaired_input_eq_window_cost d (m n) hd (hm n) χ h (fun x => (hχ x).1) δ H hi hφ hψ)
      K a hK ha (cubeScaledCutoff_square_mass d (m n) (hm n) χ hχs)
      (hfloor (m n) (hm n) P hP χ h hχ' hh hmass hχs)
  have hz : Tendsto (fun n => M n / (V n)^2) atTop (𝓝 0) := herr.2.1
  have hpz : Tendsto (fun n => p n * fallbackCost d (m n) (p n)/V n) atTop (𝓝 0) := herr.2.2
  have hshape := (((tendsto_const_nhds (x:=1-a)).add (hz.const_mul (2*H/δ))).const_mul R).add_const (R^(1-(d:ℝ)))
  have hright := ((hlim.add (hz.const_mul B)).add (hshape.const_mul C)).add hpz
  have hmt : Tendsto m atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp hj.tendsto_atTop
  have hl := (log_cube_density_tendsto d hd).comp hmt
  simpa only [mul_zero,add_zero] using le_of_tendsto_of_tendsto' hl hright hb

/-- The logarithmic cube upper coefficient agrees with the stationary lower
coefficient by localized, exactly balanced cube recovery. -/
theorem log_bStar_le_stationaryCoefficient (d : ℕ) (hd : 2 ≤ d) :
    bStar d ≤ logStationaryCoefficient d := by
  apply bStar_le_coefficient_of_laws d hd
  intro P hP hmass
  have hW : W d 0 P ≠ ⊤ := (log_W_ne_top_iff d P).2 hmass
  apply bStar_le_of_smooth_budgets d hd _ _ (roundingCoefficient_nonneg d hd)
  exact log_fixed_window_budget d hd P hP hW


end SphericalRiesz.LogCube
