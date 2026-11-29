import Riesz.Logarithmic.Residual
import Riesz.Logarithmic.Discrepancy
import Riesz.Negative.ReverseCubeComparison

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Negative SphericalRiesz.LogCube
open scoped ENNReal Topology

namespace SphericalRiesz.Localization

/-- Upper budget for the independent fallback at mass fraction p. -/
def fallbackCost (d m : ℕ) (p : ℝ) : ℝ :=
  ((m : ℝ)^d)^2 * (Real.log (1/p) + 2 * (∫ z : Rd d, inverseBall z) + 2 * Real.sqrt d) +
    (m : ℝ)^d * Real.log m

/-- The residual mean after the good branch automatically has the density,
absolute integrability, and cost required by the balanced mixture. -/
theorem residual_mixture_log_budget (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : ConfigurationLaw d) [IsFiniteMeasure A]
    (hA : ∀ᵐ μ ∂A, IsSimpleConfiguration d μ ∧
      μ (cube d (m : ℝ))ᶜ = 0 ∧ μ Set.univ = (m^d : ℕ))
    (ν : Measure (Rd d)) (hmean : ∀ D : Set (Rd d), MeasurableSet D →
      (∫⁻ μ, μ D ∂A) = ν D) (θ : ℝ≥0∞) (hθ : θ ≠ ∞)
    (hdom : θ • ν ≤ volume.restrict (cube d (m : ℝ))) (hi : Integrable (measureEnergy d m) A) :
    let η := volume.restrict (cube d (m : ℝ)) - θ • ν
    let p := (η Set.univ * ((m ^ d : ℕ) : ℝ≥0∞)⁻¹).toReal
    bLog d m ≤ θ.toReal * (∫ μ, measureEnergy d m μ ∂A) + p * fallbackCost d m p := by
  intro η p
  apply residual_mixture_cube_bound d m hd hm A hA ν hmean θ hθ hdom hi
  intro hη
  let ρ := volume.restrict (cube d (m : ℝ))
  let N : ℝ≥0∞ := (m^d : ℕ)
  let β := (η Set.univ)⁻¹ • η
  letI : IsFiniteMeasure ρ := cube_background_isFiniteMeasure d m
  letI : NullSingletonClass ρ := cube_background_nullSingletonClass d m (by omega)
  have hle : η ≤ ρ := Measure.sub_le
  letI : IsFiniteMeasure η := isFiniteMeasure_of_le ρ hle
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hN : 0 < (m:ℝ)^d := pow_pos hmR d
  letI : IsProbabilityMeasure β := ⟨by
    simpa only [β, Measure.smul_apply, smul_eq_mul] using
      ENNReal.inv_mul_cancel hη (measure_ne_top η Set.univ)⟩
  letI : NullSingletonClass β := ⟨fun x => by
    have hx : η {x} = 0 := le_antisymm ((hle {x}).trans_eq (measure_singleton x)) bot_le
    simp [β, Measure.smul_apply, hx]⟩
  have hs : ρ (cube d (m : ℝ))ᶜ = 0 := by
    simp [ρ, Measure.restrict_apply (measurableSet_cube d (m : ℝ)).compl]
  have hβs : β (cube d (m : ℝ))ᶜ = 0 := by
    have hηs : η (cube d (m : ℝ))ᶜ = 0 := le_antisymm ((hle _).trans_eq hs) bot_le
    simp [β, Measure.smul_apply, hηs]
  have hρN : ρ Set.univ = N := cube_background_mass d m
  have hpEq : p = (η Set.univ).toReal / (m:ℝ)^d := by
    simp only [p, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_pow, div_eq_mul_inv, ENNReal.toReal_pow]
  have hp : 0 < p := hpEq ▸ div_pos (ENNReal.toReal_pos hη (measure_ne_top η Set.univ)) hN
  have hp1 : p ≤ 1 := by
    rw [hpEq, div_le_one hN]
    simpa only [hρN, N, ENNReal.toReal_natCast, Nat.cast_pow, ENNReal.toReal_pow] using
      ENNReal.toReal_mono (measure_ne_top ρ Set.univ) (hle Set.univ)
  have hcoef : ENNReal.ofReal ((p * (m:ℝ)^d)⁻¹) = (η Set.univ)⁻¹ := by
    rw [hpEq, div_mul_cancel₀ _ hN.ne', ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hη (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hβdom : β ≤ ENNReal.ofReal ((p * (m:ℝ)^d)⁻¹) • ρ := by
    rw [hcoef]
    exact fun D => mul_le_mul_right (hle D) _
  have hf := iid_log_cube_budget d m hd hm p hp hp1 β hβdom
  have ht := iid_counting_energy_transfer d m hd β hβs hf.1
  exact ⟨ht.1,ht.2.trans_le hf.2⟩


/-- Actual good-window rounding law with its missing expected measure restored by iid sampling. -/
theorem cubeGoodRoundedLaw_log_budget (d m k : ℕ) (hd : 2 ≤ d)
    (R : ℝ) (hR : 0 < R) (hsize : (m : ℝ) = (2 : ℝ)^k * R)
    (χ h : Rd d → ℝ) (δ H : ℝ) (hi : CubeRepairInputHypotheses d m χ h δ H)
    (P : ConfigurationLaw d) (hP : Admissible d P)
    (hcost : Integrable (measureEnergy d m) (cubeGoodRoundedLaw d m k R χ h δ H P)) :
    let G := cubeRepairGoodEvent d m χ δ H
    let V := (m : ℝ)^d
    let ε := H*|∫ μ in G, cubeCutoffDiscrepancy d m χ μ ∂P| / V
    let θ := (1 + ENNReal.ofReal ε)⁻¹
    let A := cubeGoodRoundedLaw d m k R χ h δ H P
    let ν := cubeGoodRoundedMean d m k R χ h δ H P
    let η := volume.restrict (cube d (m : ℝ)) - θ • ν
    let p := (η Set.univ * ((m ^ d : ℕ) : ℝ≥0∞)⁻¹).toReal
    bLog d m ≤ θ.toReal * (∫ μ, measureEnergy d m μ ∂A) + p * fallbackCost d m p := by
  intro G V ε θ A ν η p
  letI := hP.1
  letI : IsFiniteMeasure A := cubeGoodRoundedLaw_isFiniteMeasure d m k R χ h
    hi.cutoff_measurable hi.correction_measurable δ H P
  apply residual_mixture_log_budget d m hd hi.side_pos A
    (cubeGoodRoundedLaw_class d m k hd R hR hsize χ h δ H hi P hP) ν
    (fun E hE => (cubeGoodRoundedMean_apply d m k R χ h δ H P E hE).symm) θ
    (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le (le_self_add :
      (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal ε))))
    (cubeGoodRoundedMean_scaled_le d m k hd R hR hsize χ h δ H hi P hP) hcost

theorem fallbackCost_div_volume_tendsto (d : ℕ) (m : ℕ → ℕ) (V p : ℕ → ℝ) (C : ℝ)
    (hm : ∀ n, 0 < m n) (hp : ∀ n, 0 ≤ p n)
    (hbound : ∀ n, p n ≤ C * V n / (((m n : ℝ)^d)^2))
    (hv : Tendsto (fun n => V n / (m n : ℝ)^d) atTop (𝓝 0))
    (hl : Tendsto (fun n => V n * Real.log (m n) / (m n : ℝ)^d) atTop (𝓝 0)) :
    Tendsto (fun n => p n * fallbackCost d (m n) (p n) / (m n : ℝ)^d) atTop (𝓝 0) := by
  let v := fun n => (m n : ℝ)^d
  have hvpos (n : ℕ) : 0 < v n := pow_pos (Nat.cast_pos.mpr (hm n)) _
  have hvone (n : ℕ) : 1 ≤ v n := one_le_pow₀ (by exact_mod_cast (hm n))
  have hm1 (n : ℕ) : (1 : ℝ) ≤ m n := by exact_mod_cast (hm n)
  obtain ⟨hlog,hent⟩ := repair_costs_of_variance (m := fun n => (m n:ℝ)) d C hm1 hp hbound hv hl
  have hy : Tendsto (fun n => v n * p n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (hvpos n).le (hp n))
    · intro n
      calc
        _ ≤ v n * (C * V n / (v n)^2) := mul_le_mul_of_nonneg_left (hbound n) (hvpos n).le
        _ = C * (V n / v n) := by field_simp [(hvpos n).ne']
    · simpa only [mul_zero] using hv.const_mul C
  have hpLog : Tendsto (fun n => p n * Real.log (m n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (hp n) (Real.log_nonneg (hm1 n)))
      (fun n => mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hp n) (hvone n)) (Real.log_nonneg (hm1 n))) hlog
  let G := 2 * (∫ z : Rd d, inverseBall z) + 2 * Real.sqrt d - 1
  have hh := (hent.add (hy.mul_const G)).add hpLog
  simp only [zero_mul,add_zero] at hh
  apply hh.congr
  intro n
  simp only [fallbackCost, v, G]
  field_simp [(pow_pos (Nat.cast_pos.mpr (hm n) : 0 < (m n:ℝ)) d).ne']
  ring

end SphericalRiesz.Localization
