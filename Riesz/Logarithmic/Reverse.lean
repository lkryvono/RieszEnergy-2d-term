import Riesz.Logarithmic.CubeLimit
import Riesz.Logarithmic.Optimal
import Riesz.Logarithmic.Localization
import Riesz.Logarithmic.BadEvent
import Riesz.Logarithmic.Discrepancy
import Riesz.Negative.ReverseCubeComparison

noncomputable section

open Filter MeasureTheory Set RieszShowcase Riesz.Asymptotics Riesz.Stationary Riesz.Negative
open scoped ENNReal Topology Classical CompactlySupported ContDiff

namespace SphericalRiesz.LogCube

/-- The real energy of one finite-energy stationary law after the scalar correction. -/
def stationaryLogCost (d : ℕ) (P : ConfigurationLaw d) : ℝ :=
  (1/2:ℝ) * ((logStationaryMass d P).toReal + ∫ t in Ioi (0:ℝ), logReference (B d) t)

/-- Taking the infimum over finite stationary laws preserves the corrected coefficient. -/
theorem bStar_le_coefficient_of_laws (d : ℕ) (hd : 2 ≤ d)
    (h : ∀ P : ConfigurationLaw d, Admissible d P → logStationaryMass d P ≠ ⊤ →
      bStar d ≤ stationaryLogCost d P) :
    bStar d ≤ logStationaryCoefficient d := by
  let c := ∫ t in Ioi (0:ℝ), logReference (B d) t
  have hb : ENNReal.ofReal (2*bStar d - c) ≤ logStationaryInf d := by
    apply le_sInf
    rintro v ⟨P, hP, rfl⟩
    by_cases hf : logStationaryMass d P = ⊤
    · rw [hf]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal hf]
      have he := h P hP hf
      change _ ≤ (1/2:ℝ)*((logStationaryMass d P).toReal+c) at he
      linarith
  have hreal := (ENNReal.ofReal_le_iff_le_toReal (logStationaryInf_lt_top d hd).ne).mp hb
  change _ ≤ (1/2:ℝ)*((logStationaryInf d).toReal+c)
  linarith

/-- Remove the microscopic cell size and smooth cutoff, in this order. -/
theorem bStar_le_of_smooth_budgets (d : ℕ) (hd : 2 ≤ d) (w C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (χ h : C_c(Rd d, ℝ)) (δ H : ℝ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ h →
      0 < δ → δ < 1 → 0 < H → (∀ x, 0 ≤ χ x ∧ χ x ≤ 1-δ) →
      (∀ x, 0 ≤ h x ∧ h x ≤ H) → (∫ x : Rd d, h x) = 1 →
      tsupport χ ⊆ cube d 1 → tsupport h ⊆ cube d 1 → (∫ x : Rd d, (χ x)^2) ≤ 1 →
      let a := ∫ x : Rd d, (χ x)^2
      let R := (2:ℝ)^k
      bStar d ≤ a*w + C * (R*(1-a) + R^(1-(d:ℝ)))) :
    bStar d ≤ w := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hR : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have htail : Tendsto (fun k : ℕ => C * ((2:ℝ)^k)^(1-(d:ℝ))) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr (show (1:ℝ)<d by exact_mod_cast (by omega : 1 < d)))).comp hR).const_mul C
    simpa only [Function.comp_def, neg_sub, mul_zero] using ht
  obtain ⟨k,hk⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  let R := (2:ℝ)^k
  let t := |w| + C*R + 1
  have ht : 0 < t := by dsimp [t, R]; positivity
  have hγ : 0 < ε/(2*t) := div_pos hε (by positivity)
  obtain ⟨χ,f,δ,H,hχsm,hfsm,hδ,hδ1,hH,hχ,hf,hm,hχs,hfs,hnear,ha⟩ :=
    exists_cubeRepair_smooth_base d _ hγ
  let a := ∫ x : Rd d, (χ x)^2
  have h1 : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have hgap : (1-a)*t < ε/2 := by
    have hh : 1-a < ε/(2*t) := by linarith only [hnear]
    have hmul := (lt_div_iff₀ (show 0 < 2*t by positivity)).mp hh
    linarith only [hmul]
  have hc := h k χ f δ H hχsm hfsm hδ hδ1 hH hχ hf hm hχs hfs ha
  change bStar d ≤ a*w + C*(R*(1-a)+R^(1-(d:ℝ))) at hc
  change C*R^(1-(d:ℝ)) < ε/2 at hk
  have habs := mul_le_mul_of_nonneg_left (neg_le_abs w) h1
  dsimp only [t] at hgap
  nlinarith only [hc, hk, hgap, habs, h1]

end SphericalRiesz.LogCube
