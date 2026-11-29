import Riesz.Logarithmic.ReverseScales
import Riesz.Logarithmic.GoodLaw

noncomputable section
open Filter MeasureTheory Set RieszShowcase Riesz.Negative Riesz.Configuration Riesz.Stationary
open scoped ENNReal Topology Classical CompactlySupported ContDiff
namespace SphericalRiesz.LogCube
open SphericalRiesz.Localization

def roundingCoefficient (d : ℕ) : ℝ := 8*(Real.sqrt d*(1/2)) + 2*cubeRoundingConstant d 1

theorem roundingCoefficient_nonneg (d : ℕ) (hd : 2 ≤ d) : 0 ≤ roundingCoefficient d := by
  have hc := (cubeRoundingConstant_pos d 1 zero_lt_one (by exact_mod_cast (show 1<d by omega))).le
  unfold roundingCoefficient
  positivity

/-- Identification of the unrounded energy on good inputs, invariant under the choice of labels. -/
def windowGoodCost (d m : ℕ) (χ h : Rd d → ℝ) (δ H : ℝ) (J : Measure (Rd d) → ℝ) : Prop :=
  ∀ (μ : Measure (Rd d)), IsSimpleConfiguration d μ → μ ∈ cubeRepairGoodEvent d m χ δ H →
    ∀ (a : ℕ) (x : Fin a → Rd d), Function.Injective x → tupleCounting d a x = μ.restrict (cube d (m:ℝ)) →
    let I := cubeLabeledRepairedInput d m a χ h μ x
    let β := volume.restrict (cube d (m:ℝ))
    finiteDiscrepancyCross d (logKernel d) I β I β = J μ

/-- Complete finite-volume inequality combining good sampling, the signed lower bound,
and the independent residual law. -/
theorem finite_log_repair_budget (d m k : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 1 ≤ R)
    (hsize : (m:ℝ) = (2:ℝ)^k*R) (χ h : Rd d → ℝ) (δ H : ℝ)
    (hi : CubeRepairInputHypotheses d m χ h δ H) (P : ConfigurationLaw d) (hP : Admissible d P)
    (hD : Integrable (fun μ => (cubeCutoffDiscrepancy d m χ μ)^2) P)
    (J : Measure (Rd d) → ℝ) (hiJ : Integrable J P) (hgood : windowGoodCost d m χ h δ H J)
    (K a : ℝ) (hK : 0 ≤ K) (ha : a ≤ 1)
    (hA : ((m:ℝ)^d)⁻¹ * (∫ x in cube d (m:ℝ), (χ x)^2) = a)
    (hfloor : ∀ᵐ μ ∂P, 
      let D := cubeCutoffDiscrepancy d m χ μ
      let V := (m:ℝ)^d
      (-(K * (V + |D| + D^2/V)) ≤ J μ)) :
    let V := (m:ℝ)^d
    let M := ∫ μ, (cubeCutoffDiscrepancy d m χ μ)^2 ∂P
    let p := repairResidualFraction d m k R χ h δ H P
    bLog d m / V ≤ (∫ μ, J μ ∂P) / V +
      K*(2*(2*H^2/δ+4*H^2/δ^2)+2) * (M/V^2) +
      roundingCoefficient d * (R*(1-a + (2*H/δ)*(M/V^2)) + R^(1-(d:ℝ))) +
      p * fallbackCost d m p / V := by
  intro V M p
  let G := cubeRepairGoodEvent d m χ δ H
  let ε := H * |∫ μ in G, cubeCutoffDiscrepancy d m χ μ ∂P| / V
  let θ := (1 + ENNReal.ofReal ε)⁻¹
  let A := cubeGoodRoundedLaw d m k R χ h δ H P
  let T := δ*V/(2*H)
  let E := roundingCoefficient d * (R*(V-(∫ x in cube d (m:ℝ), (χ x)^2)+M/T)+V*R^(1-(d:ℝ)))
  let D := K*(2*(2*H^2/δ+4*H^2/δ^2)+2)
  obtain ⟨hAi,hAe⟩ := cubeGoodRoundedLaw_log_bound d m k hd R hR hsize χ h δ H hi P hP hD J hiJ.integrableOn hgood
  have hb := cubeGoodRoundedLaw_log_budget d m k hd R (zero_lt_one.trans_le hR) hsize χ h δ H hi P hP hAi
  have herr := log_cube_good_event_cost d m k hd R (zero_lt_one.trans_le hR) hsize χ h δ H hi P hP hD J hiJ K hK hfloor
  change bLog d m ≤ θ.toReal * (∫ μ, measureEnergy d m μ ∂A) + p*fallbackCost d m p at hb
  change (∫ μ, measureEnergy d m μ ∂A) ≤ (∫ μ in G, J μ ∂P) + E at hAe
  change θ.toReal * (∫ μ in G, J μ ∂P) ≤ (∫ μ, J μ ∂P) + D*(M/V) at herr
  have hVp : 0 < V := pow_pos (Nat.cast_pos.mpr hi.side_pos) d
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg hi.correction_bound_pos.le (abs_nonneg _)) hVp.le
  have hθ1 : θ.toReal ≤ 1 := by
    rw [show θ.toReal = (1+ε)⁻¹ by simp [θ, ENNReal.toReal_add, ENNReal.toReal_ofReal hε]]
    exact (inv_le_one₀ (by positivity)).mpr (by linarith)
  have hCI : (∫ x in cube d (m:ℝ), (χ x)^2) = a*V := by
    change V⁻¹ * _ = a at hA
    calc _ = (V⁻¹*(∫ x in cube d (m:ℝ), (χ x)^2))*V := by field_simp [hVp.ne']
         _ = _ := by rw [hA]
  have hT : 0 < T := div_pos (mul_pos hi.slack_pos hVp) (mul_pos two_pos hi.correction_bound_pos)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hc := roundingCoefficient_nonneg d hd
  have hRp := zero_lt_one.trans_le hR
  have hpow : 0 ≤ R^(1-(d:ℝ)) := Real.rpow_nonneg hRp.le _
  have hE : 0 ≤ E := by
    dsimp only [E]
    rw [hCI]
    have hVdiff : 0 ≤ V-a*V := by linarith only [mul_le_mul_of_nonneg_right ha hVp.le]
    positivity
  have hv := mul_le_mul_of_nonneg_left hAe (show 0 ≤ θ.toReal from ENNReal.toReal_nonneg)
  rw [mul_add] at hv
  have hfin : bLog d m ≤ (∫ μ, J μ ∂P) + D*(M/V) + E + p*fallbackCost d m p := by
    linarith only [hb,hv,herr,mul_le_mul_of_nonneg_right hθ1 hE]
  apply (div_le_div_of_nonneg_right hfin hVp.le).trans_eq
  dsimp only [D,E,T]
  rw [hCI]
  field_simp [hVp.ne',hi.slack_pos.ne',hi.correction_bound_pos.ne']
  <;> ring
end SphericalRiesz.LogCube
