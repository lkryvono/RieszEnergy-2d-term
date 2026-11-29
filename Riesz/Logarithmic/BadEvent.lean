import Riesz.Negative.ReverseCubeComparison

/-! Loss from discarding the exceptional discrepancy event in logarithmic localization. -/

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Negative
open scoped ENNReal Topology

namespace SphericalRiesz

theorem log_good_event_cost {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (G : Set α) (hG : MeasurableSet G)
    (D J : α → ℝ) (hiD : Integrable (fun x => (D x)^2) P) (hiJ : Integrable J P)
    (V C θ : ℝ) (hV : 0 < V) (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hfloor : ∀ᵐ x ∂P, -(C * (V + |D x| + (D x)^2 / V)) ≤ J x) :
    θ * (∫ x in G, J x ∂P) ≤
      (∫ x, J x ∂P) + C * (2 * V) * (1 - θ * P.real G)
        + C * (2 / V) * ∫ x, (D x)^2 ∂P := by
  let w := G.indicator (fun _ : α => θ)
  have hw : Integrable w P := (integrable_const θ).indicator hG
  have hw' : Integrable (fun x => 1 - w x) P := (integrable_const (1 : ℝ)).sub hw
  have hiL := (hiJ.const_mul θ).indicator hG
  have hi₁ := hw'.const_mul (C * (2 * V))
  have hi₂ := hiD.const_mul (C * (2 / V))
  have hp : ∀ᵐ x ∂P, G.indicator (fun x => θ * J x) x ≤
      J x + C * (2 * V) * (1 - w x) + C * (2 / V) * (D x)^2 := by
    filter_upwards [hfloor] with x hJ
    have hD : |D x| ≤ V + (D x)^2 / V := by
      calc
        _ ≤ (V^2 + (D x)^2) / V := (le_div_iff₀ hV).mpr (by
          nlinarith only [sq_nonneg (V - |D x|), sq_abs (D x), mul_nonneg hV.le (abs_nonneg (D x))])
        _ = _ := by field_simp
    have hh : -(C * (2 * V + (2 / V) * (D x)^2)) ≤ J x := by
      apply le_trans _ hJ
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ hC
      simp only [div_eq_mul_inv] at hD ⊢
      linarith only [hD]
    by_cases hx : x ∈ G
    · simp only [w, Set.indicator_of_mem hx]
      have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hθ')
      have hd := mul_nonneg (mul_nonneg (mul_nonneg hC (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV.le))
        (sq_nonneg (D x))) hθ
      linarith only [h, hd]
    · simpa only [w, Set.indicator_of_notMem hx, sub_zero, mul_one] using
        (show 0 ≤ J x + C * (2 * V) + C * (2 / V) * (D x)^2 by linarith only [hh])
  have h := integral_mono_ae hiL ((hiJ.add hi₁).add hi₂) hp
  have hwint : (∫ x, w x ∂P) = θ * P.real G := by
    rw [show w = G.indicator (fun _ : α => θ) from rfl, integral_indicator hG, setIntegral_const]
    simp [smul_eq_mul, mul_comm]
  rw [integral_indicator hG, integral_const_mul] at h
  change _ ≤ ∫ x, J x + C * (2 * V) * (1 - w x) + C * (2 / V) * (D x)^2 ∂P at h
  have hji : Integrable (fun x => J x + C * (2 * V) * (1 - w x)) P := hiJ.add hi₁
  rw [integral_add hji hi₂, integral_add hiJ hi₁, integral_const_mul,
    integral_sub (integrable_const _) hw, integral_const, probReal_univ, one_smul, hwint,
    integral_const_mul] at h
  exact h

/-- For the actual rounded cube mixture, compensating for the missing bad inputs
costs at most a fixed multiple of the discrepancy second moment divided by volume. -/
theorem log_cube_good_event_cost (d m k : ℕ) (hd : 2 ≤ d)
    (R : ℝ) (hR : 0 < R) (hsize : (m : ℝ) = (2 : ℝ)^k * R)
    (χ h : Rd d → ℝ) (δ H : ℝ) (hi : CubeRepairInputHypotheses d m χ h δ H)
    (P : ConfigurationLaw d) (hP : Admissible d P)
    (hiD : Integrable (fun μ => (cubeCutoffDiscrepancy d m χ μ)^2) P)
    (J : Measure (Rd d) → ℝ) (hiJ : Integrable J P) (C : ℝ) (hC : 0 ≤ C)
    (hfloor : ∀ᵐ μ ∂P,
      let D := cubeCutoffDiscrepancy d m χ μ
      let V := (m : ℝ)^d
      (-(C * (V + |D| + D^2 / V)) ≤ J μ)) :
    let G := cubeRepairGoodEvent d m χ δ H
    let D := cubeCutoffDiscrepancy d m χ
    let V := (m : ℝ)^d
    let ε := H * |∫ μ in G, D μ ∂P| / V
    let θ := (1 + ENNReal.ofReal ε)⁻¹
    let M := ∫ μ, (D μ)^2 ∂P
    θ.toReal * (∫ μ in G, J μ ∂P) ≤
      (∫ μ, J μ ∂P) + C * (2 * (2*H^2/δ + 4*H^2/δ^2) + 2) * (M / V) := by
  letI := hP.1
  let G := cubeRepairGoodEvent d m χ δ H
  let D := cubeCutoffDiscrepancy d m χ
  let V := (m : ℝ)^d
  let ε := H * |∫ μ in G, D μ ∂P| / V
  let M := ∫ μ, (D μ)^2 ∂P
  let A := 2*H^2/δ + 4*H^2/δ^2
  let θ := (1 + ENNReal.ofReal ε)⁻¹
  have hG : MeasurableSet G := measurableSet_cubeRepairGoodEvent d m χ hi.cutoff_measurable δ H
  have hV : 0 < V := pow_pos (Nat.cast_pos.mpr hi.side_pos) d
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg hi.correction_bound_pos.le (abs_nonneg _)) hV.le
  have hθ : θ.toReal = (1+ε)⁻¹ := by
    simp only [θ, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top
      ENNReal.ofReal_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal hε]
  have h1 : 0 < 1+ε := by positivity
  have hθle : θ.toReal ≤ 1 := by rw [hθ]; exact (inv_le_one₀ h1).mpr (by linarith)
  have hres := cubeGoodResidualWeight_eq_and_bound d m k hd R hR hsize χ h δ H hi P hP hiD
  have hnum : (ε + P.real Gᶜ) / (1+ε) ≤ A * M / V^2 := hres.1 ▸ hres.2
  have hv : 1 - θ.toReal * P.real G ≤ A * M / V^2 := by
    refine le_trans (le_of_eq ?_) hnum
    rw [hθ, probReal_compl_eq_one_sub hG]
    field_simp [h1.ne']
    ring
  have hcost := log_good_event_cost P G hG D J hiD hiJ V C θ.toReal hV hC
    ENNReal.toReal_nonneg hθle hfloor
  change θ.toReal * _ ≤ _ + C * (2*A+2) * (M/V)
  refine hcost.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hv (show 0 ≤ C * (2*V) by positivity)
  calc
    _ ≤ (∫ μ, J μ ∂P) + C * (2*V) * (A*M/V^2) + C*(2/V)*M :=
      add_le_add_left (add_le_add_right hmul _) _
    _ = _ := by field_simp [hV.ne']; ring

end SphericalRiesz
