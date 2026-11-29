import Riesz.Logarithmic.WindowCost
import Riesz.Logarithmic.LowLimit
import Riesz.Logarithmic.HighLimit
import Riesz.Logarithmic.WindowFrullani

noncomputable section
open MeasureTheory Filter Set RieszShowcase Riesz.Stationary Riesz.Configuration Riesz.Asymptotics
open scoped ENNReal Topology ContDiff CompactlySupported

namespace SphericalRiesz.Localization

def dyadicWindowEnergy (d : ℕ) (χ h : C_c(Rd d, ℝ)) (j : ℕ) (μ : Measure (Rd d)) : ℝ :=
  logWindowCost d χ h ((2 : ℝ)^j) (pow_pos (by norm_num) _) (countingOfSimple d μ)

theorem dyadicWindowEnergy_reduce (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (hm : (∫ x, h x) = 1)
    (hfr : ∀ j : ℕ, ∀ᵐ η ∂countingLawOfSimple d P,
      let L := (2:ℝ)^j
      let hL : 0 < L := pow_pos (by norm_num) _
      let f := fun u => (logWindowHeat d χ h L hL η u -
        logWindowDiagonal d χ L hL η * (1-Real.exp (-u))) / u
      IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi 0, f u) = 2 * logWindowCost d χ h L hL η)
    (hi : ∀ j : ℕ, Integrable (logWindowHigh d χ h ((2:ℝ)^j) (pow_pos (by norm_num) j)) (countingLawOfSimple d P))
    (hl : Tendsto (fun j : ℕ => (∫ η, logWindowHigh d χ h ((2:ℝ)^j) (pow_pos (by norm_num) j) η
      ∂countingLawOfSimple d P)/((2:ℝ)^j)^d) atTop (𝓝 (compactAnchorSquareMass d χ *
        ((∫⁻ u in Ioi (1:ℝ), positiveTailWeight 0 u * Q d P u).toReal - (highLogKernelMass d).toReal)))) :
    (∀ j, Integrable (dyadicWindowEnergy d χ h j) P) ∧
      Tendsto (fun j => (∫ μ, dyadicWindowEnergy d χ h j μ ∂P) / ((2:ℝ)^j)^d) atTop
        (𝓝 (compactAnchorSquareMass d χ * stationaryLogCost d P)) := by
  let L := fun j : ℕ => (2:ℝ)^j
  have hL : ∀ j, 0 < L j := fun j => pow_pos (by norm_num) j
  have hLL : Tendsto L atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hlo (j : ℕ) : Integrable (logWindowLow d χ h (L j) (hL j)) (countingLawOfSimple d P) :=
    (logLowEnergy_finite d hd P hP hW χ h hχsm hhsm hχ hh hm (L j) (hL j)).2.1
  have hlim := logLowEnergy_tendsto d hd P hP hW χ h hχsm hhsm hχ hh hm L hL hLL
  have hlow : Tendsto (fun j => (∫ η, logWindowLow d χ h (L j) (hL j) η ∂countingLawOfSimple d P)/(L j)^d)
      atTop (𝓝 (compactAnchorSquareMass d χ *
        (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u).toReal)) := by
    simpa only [div_eq_inv_mul, logWindowLow, logLowEnergy, logWindowHeat, logLowIntegrand, compactAnchorSquareMass] using hlim
  obtain ⟨hint, hlimit⟩ := logWindowCost_limit_of_heat_ranges d hd P hP hW χ h L hL hfr hlo hi hlow hl
  have hμ (j : ℕ) := logWindowCost_ambient d P χ h (L j) (hL j) (hint j)
  exact ⟨fun j => (hμ j).1, hlimit.congr fun j => congrArg (· / (L j)^d) (hμ j).2.symm⟩


/-- Sharp normalized limit of the actual signed logarithmic cost in growing windows.
Every window cost here is integrable under the given stationary input law. -/
theorem dyadicWindowEnergy_limit (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x) (hm : (∫ x, h x) = 1) :
    (∀ j, Integrable (dyadicWindowEnergy d χ h j) P) ∧
      Tendsto (fun j => (∫ μ, dyadicWindowEnergy d χ h j μ ∂P) / ((2:ℝ)^j)^d) atTop
        (𝓝 (compactAnchorSquareMass d χ * stationaryLogCost d P)) := by
  apply dyadicWindowEnergy_reduce d hd P hP hW χ h hχsm hhsm hχ hh hm
  · intro j
    exact window_frullani_ae d hd P hP χ h hχ hh hm ((2:ℝ)^j) (pow_pos (by norm_num) j)
  · intro j
    exact logHighPhysical_integrable d (by omega) P hP ((log_W_ne_top_iff d P).mp hW) χ h
      hχ hh hm ((2:ℝ)^j) (one_le_pow₀ (by norm_num))
  · exact logHighPhysical_tendsto d hd P hP hW χ h hχ hh hχsm hm


end SphericalRiesz.Localization
