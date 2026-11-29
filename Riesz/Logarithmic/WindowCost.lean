import Riesz.Logarithmic.NeutralTail
import Riesz.Logarithmic.Neutral
import Riesz.Logarithmic.Reference
import Riesz.Stationary.NegativeLocalization

noncomputable section

open MeasureTheory Filter Set RieszShowcase Riesz.Stationary Riesz.Asymptotics Riesz.Configuration
open scoped ENNReal Topology CompactlySupported

namespace SphericalRiesz.Localization

def logWindowCost (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ :=
  Riesz.Analysis.signedKernelQuadratic (LogCube.logKernel d) (negativeR1ScaledInput d χ h L hL η)

def logWindowDiagonal (d : ℕ) (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ :=
  ∫ x, ((angularScaledCompactWindow d χ L hL) x)^2 ∂η.val

def headShift (u : ℝ) := u⁻¹ * (Real.exp (-u) - 1)
def tailShift (u : ℝ) := u⁻¹ * Real.exp (-u)
def logDiagonalShift := (∫ u in Ioc (0:ℝ) 1, headShift u) + ∫ u in Ioi (1:ℝ), tailShift u

theorem integrable_headShift : IntegrableOn headShift (Ioc 0 1) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  apply hi.mono' (by unfold headShift; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [headShift, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu.1),
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1.le)))]
  calc
    _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (inv_nonneg.mpr hu.1.le)
    _ = _ := inv_mul_cancel₀ hu.1.ne'

theorem integrable_tailShift : IntegrableOn tailShift (Ioi 1) := by
  apply (integrableOn_exp_neg_Ioi 1).mono' (by unfold tailShift; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
  rw [tailShift, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ u⁻¹ * Real.exp (-u))]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) ((inv_le_one₀ (zero_lt_one.trans hu)).mpr hu.le)

theorem split_neutral_heat (q : ℝ → ℝ) (A : ℝ)
    (hf : IntegrableOn (fun u => (q u - A * (1 - Real.exp (-u))) / u) (Ioi 0)) :
    IntegrableOn (fun u => u⁻¹ * q u) (Ioc 0 1) ∧
    IntegrableOn (fun u => (q u - A) / u) (Ioi 1) ∧
    (∫ u in Ioi (0:ℝ), (q u - A * (1 - Real.exp (-u))) / u) =
      (∫ u in Ioc (0:ℝ) 1, u⁻¹ * q u) + (∫ u in Ioi (1:ℝ), (q u-A)/u) + A*logDiagonalShift := by
  let f := fun u => (q u - A * (1 - Real.exp (-u))) / u
  have hi₁ : IntegrableOn f (Ioc 0 1) := hf.mono_set (fun _ hu => hu.1)
  have hi₂ : IntegrableOn f (Ioi 1) := hf.mono_set (fun u (hu : 1 < u) => (show 0 < u from zero_lt_one.trans hu))
  have e₁ : (fun u => u⁻¹ * q u) = fun u => f u - A * headShift u := by
    funext u; dsimp [f, headShift]; ring
  have e₂ : (fun u => (q u-A)/u) = fun u => f u - A * tailShift u := by
    funext u; dsimp [f, tailShift]; ring
  rw [e₁, e₂]
  refine ⟨hi₁.sub (integrable_headShift.const_mul A), hi₂.sub (integrable_tailShift.const_mul A), ?_⟩
  change (∫ u in Ioi 0, f u) = _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one),
    setIntegral_union (s := Ioc (0:ℝ) 1) (t := Ioi (1:ℝ)) (Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy) measurableSet_Ioi hi₁ hi₂,
    integral_sub hi₁ (integrable_headShift.const_mul A), integral_sub hi₂ (integrable_tailShift.const_mul A),
    integral_const_mul, integral_const_mul, logDiagonalShift]
  ring

private theorem diagonal_compact_mean_nonneg
    (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (u : C_c(Rd d, ℝ)) (hu : ∀ x, 0 ≤ u x) :
    Integrable (fun η : CountingConfiguration d => ∫ x, u x ∂η.val)
        (countingLawOfSimple d P) ∧
    (∫ η : CountingConfiguration d, (∫ x, u x ∂η.val)
        ∂countingLawOfSimple d P) = ∫ x, u x ∂volume := by
  let Qc := countingLawOfSimple d P
  let F : CountingConfiguration d → ℝ≥0∞ :=
    fun η => ∫⁻ x, ENNReal.ofReal (u x) ∂η.val
  have hFm : Measurable F :=
    (Measure.measurable_lintegral u.continuous.measurable.ennreal_ofReal).comp
      measurable_subtype_coe
  have hmean : (∫⁻ η, F η ∂Qc) = ∫⁻ x, ENNReal.ofReal (u x) ∂volume := by
    have h := originalAdmissible_mean_lintegral d P hP
      (fun x => ENNReal.ofReal (u x)) u.continuous.measurable.ennreal_ofReal
    rw [← countingLawOfSimple_map_val d P hP.2.1] at h
    exact (lintegral_map (Measure.measurable_lintegral
      u.continuous.measurable.ennreal_ofReal) measurable_subtype_coe).symm.trans h
  have hvolfin : (∫⁻ x, ENNReal.ofReal (u x) ∂volume) ≠ ∞ :=
    (ofReal_integral_eq_lintegral_ofReal u.integrable
      (Eventually.of_forall hu)).symm.trans_ne ENNReal.ofReal_ne_top
  have hFfin : (∫⁻ η, F η ∂Qc) ≠ ∞ := hmean.trans_ne hvolfin
  have hpoint (η : CountingConfiguration d) :
      (F η).toReal = ∫ x, u x ∂η.val :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu)
      u.integrable.aestronglyMeasurable).symm
  have hI : Integrable (fun η => (F η).toReal) Qc :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFfin
  refine ⟨hI.congr (Eventually.of_forall hpoint), ?_⟩
  calc
    _ = ∫ η, (F η).toReal ∂Qc :=
      integral_congr_ae (Eventually.of_forall (fun η => (hpoint η).symm))
    _ = (∫⁻ η, F η ∂Qc).toReal :=
      integral_toReal hFm.aemeasurable (ae_lt_top hFm hFfin)
    _ = (∫⁻ x, ENNReal.ofReal (u x) ∂volume).toReal := congrArg ENNReal.toReal hmean
    _ = _ := (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hu) u.integrable.aestronglyMeasurable).symm


theorem logWindowDiagonal_mean (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L) :
    Integrable (logWindowDiagonal d χ L hL) (countingLawOfSimple d P) ∧
    (∫ η, logWindowDiagonal d χ L hL η ∂countingLawOfSimple d P) =
      L^d * compactAnchorSquareMass d χ := by
  let φ := angularScaledCompactWindow d χ L hL
  have h := diagonal_compact_mean_nonneg d P hP (φ * φ) (fun x => mul_self_nonneg (φ x))
  have hscale : (∫ x : Rd d, φ x * φ x) = L^d * compactAnchorSquareMass d χ := by
    simpa only [φ, angularScaledCompactWindow_apply, compactAnchorSquareMass, ← sq,
      Rd, finrank_euclideanSpace_fin, smul_eq_mul] using
      (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Rd d))
        (fun x => (χ x)^2) (R := L) hL.le)
  unfold logWindowDiagonal
  simpa only [sq, φ, CompactlySupportedContinuousMap.mul_apply] using And.intro h.1 (h.2.trans hscale)

private theorem endpoint_integral_toReal (m : Measure ℝ) (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) (h : ∫⁻ u, g u ∂m ≠ ∞) :
    Integrable (fun u => (g u).toReal) m ∧
    (∫ u, (g u).toReal ∂m) = (∫⁻ u, g u ∂m).toReal :=
  ⟨integrable_toReal_of_lintegral_ne_top hg.aemeasurable h,
    integral_toReal hg.aemeasurable (ae_lt_top hg h)⟩

def stationaryLogCost (d : ℕ) (P : ConfigurationLaw d) : ℝ :=
  (1/2 : ℝ) * ((logStationaryMass d P).toReal + ∫ u in Ioi (0:ℝ), logReference (B d) u)

/-- Low and high Mellin masses together with the finite diagonal correction restore the
real stationary logarithmic objective with its renormalization. -/
theorem stationaryLogCost_split (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u).toReal +
      ((∫⁻ u in Ioi (1:ℝ), positiveTailWeight 0 u * Q d P u).toReal -
        (highLogKernelMass d).toReal) + logDiagonalShift = 2 * stationaryLogCost d P := by
  let r := fun u : ℝ => ENNReal.ofReal u⁻¹ * gaussianRemainder d P u
  let q := fun u : ℝ => (gaussianRemainder d P u).toReal + (1 - min 1 (B d u))
  have hrm : Measurable r := measurable_id.inv.ennreal_ofReal.mul (measurable_gaussianRemainder_positiveTail d P)
  have hfin : (∫⁻ u in Ioi (0:ℝ), r u) ≠ ∞ := (log_W_ne_top_iff d P).mp hW
  have h₀ := endpoint_integral_toReal (volume.restrict (Ioi (0:ℝ))) r hrm hfin
  have h₁ := endpoint_integral_toReal (volume.restrict (Ioc (0:ℝ) 1)) r hrm
    (ne_top_of_le_ne_top hfin (lintegral_mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun x hx => hx.1)))
  have href := integrable_logReference_B d hd
  have eqfull : (fun u => (q u - 1 * (1 - Real.exp (-u))) / u) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun u => (r u).toReal + logReference (B d) u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    simp only [q, r, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le), logReference]
    ring
  have eqhead : (fun u => u⁻¹ * q u) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] fun u => (r u).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [q, r, min_eq_left (one_le_B_of_le_pi d u hu.1 (hu.2.trans (by linarith only [Real.two_le_pi]))),
      sub_self, add_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hu.1.le)]
  have htail := finite_lintegral_toReal_sub_eq_integral (volume.restrict (Ioi (1:ℝ)))
    (fun u => positiveTailWeight 0 u * Q d P u) (fun u => positiveTailWeight 0 u * ENNReal.ofReal (B d u))
    ((measurable_positiveTailWeight 0).mul (measurable_Q_positiveTail d P)) (measurable_positiveTailBackground d 0)
    (logTailQ_lintegral_ne_top d (by omega) P hfin) (highLogKernelMass_ne_top d (by omega))
  have eqtail : (fun u => (q u - 1) / u) =ᵐ[volume.restrict (Ioi (1:ℝ))]
      fun u => (positiveTailWeight 0 u * Q d P u).toReal -
        (positiveTailWeight 0 u * ENNReal.ofReal (B d u)).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hpos := zero_lt_one.trans hu
    simp only [q, positiveTailWeight, zero_div, zero_sub, Real.rpow_neg_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
      ENNReal.toReal_ofReal (show 0 ≤ B d u from Real.rpow_nonneg (div_pos Real.pi_pos hpos).le _)]
    have hc := gaussianRemainder_toReal_sub_B d P hP u hpos
      (Q_ne_top_of_W_ne_top_of_neg_two_lt d 0 (by norm_num) P hW u hpos)
    linear_combination -u⁻¹ * hc
  have hsplit := (split_neutral_heat q 1 ((h₀.1.add href).congr eqfull.symm)).2.2
  rw [integral_congr_ae eqfull, integral_add h₀.1 href, h₀.2, integral_congr_ae eqhead, h₁.2,
    integral_congr_ae eqtail, ← htail, one_mul] at hsplit
  change _ + (_ - _) + _ = 2*((1/2)*((∫⁻ u in Ioi (0:ℝ), r u).toReal + _))
  rw [hsplit]
  unfold highLogKernelMass
  ring

def logWindowHeat (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) (u : ℝ) : ℝ :=
  Riesz.Analysis.signedKernelQuadratic (fun x y : Rd d => Real.exp (-u * ‖x-y‖^2))
    (negativeR1ScaledInput d χ h L hL η)

def logWindowLow (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ :=
  ∫ u in Ioc (0:ℝ) 1, u⁻¹ * logWindowHeat d χ h L hL η u

def logWindowHigh (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) : ℝ :=
  ∫ u in Ioi (1:ℝ), (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η) / u

/-- Recover the integrability and the physical window energy in law from the two finite frequency ranges. -/
theorem logWindowCost_expectation (d : ℕ) (P : ConfigurationLaw d) (hP : Admissible d P)
    (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (hfr : ∀ᵐ η ∂countingLawOfSimple d P,
      let f := fun u => (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η * (1-Real.exp (-u))) / u
      IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi 0, f u) = 2 * logWindowCost d χ h L hL η)
    (hlow : Integrable (logWindowLow d χ h L hL) (countingLawOfSimple d P))
    (hhigh : Integrable (logWindowHigh d χ h L hL) (countingLawOfSimple d P)) :
    Integrable (logWindowCost d χ h L hL) (countingLawOfSimple d P) ∧
    (∫ η, logWindowCost d χ h L hL η ∂countingLawOfSimple d P) / L^d =
      (1/2 : ℝ) * ((∫ η, logWindowLow d χ h L hL η ∂countingLawOfSimple d P)/L^d +
        (∫ η, logWindowHigh d χ h L hL η ∂countingLawOfSimple d P)/L^d +
        compactAnchorSquareMass d χ * logDiagonalShift) := by
  obtain ⟨hDia, eDia⟩ := logWindowDiagonal_mean d P hP χ L hL
  let E := fun η => (1/2:ℝ) * ((logWindowLow d χ h L hL η + logWindowHigh d χ h L hL η) +
      logWindowDiagonal d χ L hL η * logDiagonalShift)
  have heq : logWindowCost d χ h L hL =ᵐ[countingLawOfSimple d P] E := by
    filter_upwards [hfr] with η hf
    have hs := (split_neutral_heat (logWindowHeat d χ h L hL η) (logWindowDiagonal d χ L hL η) hf.1).2.2
    have eq := hf.2.symm.trans hs
    change 2 * _ = (logWindowLow d χ h L hL η + logWindowHigh d χ h L hL η) +
      logWindowDiagonal d χ L hL η * logDiagonalShift at eq
    dsimp only [E]
    linarith only [eq]
  have hs : Integrable (fun η => logWindowLow d χ h L hL η + logWindowHigh d χ h L hL η)
      (countingLawOfSimple d P) := hlow.add hhigh
  have hE : Integrable E (countingLawOfSimple d P) := (hs.add (hDia.mul_const _)).const_mul _
  refine ⟨hE.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  dsimp only [E]
  rw [integral_const_mul, integral_add hs (hDia.mul_const _), integral_add hlow hhigh, integral_mul_const, eDia]
  field_simp [(pow_pos hL d).ne']

theorem logWindowCost_ambient (d : ℕ) (P : ConfigurationLaw d) (χ h : C_c(Rd d, ℝ))
    (L : ℝ) (hL : 0 < L) (hi : Integrable (logWindowCost d χ h L hL) (countingLawOfSimple d P)) :
    Integrable (fun μ => logWindowCost d χ h L hL (countingOfSimple d μ)) P ∧
    (∫ μ, logWindowCost d χ h L hL (countingOfSimple d μ) ∂P) =
      ∫ η, logWindowCost d χ h L hL η ∂countingLawOfSimple d P :=
  ⟨(integrable_map_measure hi.aestronglyMeasurable (measurable_countingOfSimple d).aemeasurable).mp hi,
    (integral_map (measurable_countingOfSimple d).aemeasurable hi.aestronglyMeasurable).symm⟩

open scoped ContDiff in
theorem logWindowCost_limit_of_heat_ranges (d : ℕ) (hd : 2 ≤ d) (P : ConfigurationLaw d)
    (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) (χ h : C_c(Rd d, ℝ))
    (L : ℕ → ℝ) (hL : ∀ j, 0 < L j)
    (hfr : ∀ j, ∀ᵐ η ∂countingLawOfSimple d P,
      let f := fun u => (logWindowHeat d χ h (L j) (hL j) η u -
        logWindowDiagonal d χ (L j) (hL j) η * (1-Real.exp (-u))) / u
      IntegrableOn f (Ioi 0) ∧ (∫ u in Ioi 0, f u) = 2 * logWindowCost d χ h (L j) (hL j) η)
    (hl : ∀ j, Integrable (logWindowLow d χ h (L j) (hL j)) (countingLawOfSimple d P))
    (hh : ∀ j, Integrable (logWindowHigh d χ h (L j) (hL j)) (countingLawOfSimple d P))
    (hlo : Tendsto (fun j => (∫ η, logWindowLow d χ h (L j) (hL j) η ∂countingLawOfSimple d P)/(L j)^d)
      atTop (𝓝 (compactAnchorSquareMass d χ *
        (∫⁻ u in Ioc (0:ℝ) 1, ENNReal.ofReal u⁻¹ * gaussianRemainder d P u).toReal)))
    (hhi : Tendsto (fun j => (∫ η, logWindowHigh d χ h (L j) (hL j) η ∂countingLawOfSimple d P)/(L j)^d)
      atTop (𝓝 (compactAnchorSquareMass d χ *
        ((∫⁻ u in Ioi (1:ℝ), positiveTailWeight 0 u * Q d P u).toReal - (highLogKernelMass d).toReal)))) :
    (∀ j, Integrable (logWindowCost d χ h (L j) (hL j)) (countingLawOfSimple d P)) ∧
    Tendsto (fun j => (∫ η, logWindowCost d χ h (L j) (hL j) η ∂countingLawOfSimple d P)/(L j)^d)
      atTop (𝓝 (compactAnchorSquareMass d χ * stationaryLogCost d P)) := by
  have he (j : ℕ) := logWindowCost_expectation d P hP χ h (L j) (hL j) (hfr j) (hl j) (hh j)
  refine ⟨fun j => (he j).1, ?_⟩
  have hr := (((hlo.add hhi).add_const (compactAnchorSquareMass d χ * logDiagonalShift)).const_mul (1/2:ℝ)).congr
    (fun j => (he j).2.symm)
  convert hr using 2
  linear_combination -(compactAnchorSquareMass d χ / 2) * (stationaryLogCost_split d hd P hP hW)

end SphericalRiesz.Localization
