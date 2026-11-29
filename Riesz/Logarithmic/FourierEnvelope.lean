import Riesz.Logarithmic.Localization
import Riesz.Stationary.NeutralizedFourierBounds
import Riesz.Stationary.AngularMellinEstimates
import Riesz.Stationary.AngularSpectrumPolynomialTail

/-! Uniform bounds for the neutralized logarithmic Mellin head. -/

noncomputable section

open MeasureTheory Filter RieszShowcase Riesz.Stationary Set
open scoped ENNReal Topology CompactlySupported

namespace SphericalRiesz.Localization

def logNeutralHeadProfile (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (k : Rd d) : ℝ :=
  ∫ v, angularMellinReal d 0 (L⁻¹ • v) *
    Complex.normSq (neutralizedAngularAmplitude d χ h (L • k) v)

/-- Two global inverse-power bounds for the endpoint Mellin multiplier. -/
theorem log_mellin_bounds (d : ℕ) (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : Rd d,
      angularMellinReal d 0 x * ‖x‖ ^ d ≤ A ∧
      angularMellinReal d 0 x * ‖x‖ ^ (d+1) ≤ A := by
  let p := angularMellinOrder d 0
  let a := angularMellinPrefactor d * (4 : ℝ)^p * Real.Gamma p
  let b := (angularMellinPrefactor d * (8 : ℝ)^p * Real.Gamma p) *
    ((2 : ℝ)^(d+1) * (((d+1).factorial : ℝ) / (1/8:ℝ)^(d+1)))
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := by dsimp [p, angularMellinOrder]; linarith
  have ha : 0 < a := mul_pos (mul_pos (angularMellinPrefactor_pos d)
    (Real.rpow_pos_of_pos (by norm_num) _)) (Real.Gamma_pos_of_pos hp)
  have hb : 0 ≤ b := by dsimp [b]; positivity [angularMellinPrefactor_pos d, Real.Gamma_pos_of_pos hp]
  refine ⟨a+b, by positivity, fun x => ?_⟩
  have h₀ := angularMellinReal_le_riesz d hd' x
  have h₁ : angularMellinReal d 0 x * ‖x‖^d ≤ a := by
    by_cases hx : x = 0
    · subst x; simp [zero_pow (by omega : d ≠ 0), ha.le]
    simp only [sub_zero, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at h₀
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) d)).mp
      (by simpa only [a,p,div_eq_mul_inv] using h₀)
  refine ⟨h₁.trans (le_add_of_nonneg_right hb), ?_⟩
  by_cases hx : 1 ≤ ‖x‖
  · have h₂ := angularMellinReal_le_polynomial_tail d (d+1) hd' hx
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at h₂
    have h₃ : angularMellinReal d 0 x * (1+‖x‖)^(d+1) ≤ b :=
      (le_div_iff₀ (by positivity)).mp (by simpa only [b,p,div_eq_mul_inv] using h₂)
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖x‖ ≤ 1+‖x‖) _)
      ENNReal.toReal_nonneg).trans (h₃.trans (le_add_of_nonneg_left ha.le))
  · rw [pow_succ, ← mul_assoc]
    exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hx)
      (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (norm_nonneg _) _))).trans_eq
      (mul_one _)).trans (h₁.trans (le_add_of_nonneg_right hb))


private theorem measurable_nAmp (d : ℕ) (χ h : C_c(Rd d, ℝ)) (t : Rd d) :
    Measurable (fun v => Complex.normSq (neutralizedAngularAmplitude d χ h t v)) :=
  Complex.continuous_normSq.measurable.comp
    (((measurable_compactAngularAmplitude d χ).comp (measurable_id.sub measurable_const)).sub
      (measurable_const.mul (measurable_compactAngularAmplitude d h)))

open scoped ContDiff in
private theorem density_integrable (d : ℕ) (χ : C_c(Rd d, ℝ)) (hχ : ContDiff ℝ ∞ χ) :
    Integrable (compactAngularDensity d χ) volume := by
  obtain ⟨C,hC,hm⟩ := compactSmoothWindow_angular_density_decay d χ hχ
  have hg : Integrable (fun v : Rd d => (1+‖v‖)^(-((2*d+2 : ℕ):ℝ))) volume :=
    integrable_one_add_norm (E := Rd d) (μ := volume) (by
      simp only [Rd, finrank_euclideanSpace_fin]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
  exact (hg.const_mul C).mono' (measurable_compactAngularDensity d χ).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (compactAngularDensity_nonneg _ _ _)]
      exact hm x)

open scoped ContDiff in
theorem log_neutral_L2_bound (d : ℕ) (χ h : C_c(Rd d, ℝ))
    (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : Rd d,
      Integrable (fun v => Complex.normSq (neutralizedAngularAmplitude d χ h t v)) volume ∧
      (∫ v, Complex.normSq (neutralizedAngularAmplitude d χ h t v)) ≤ B := by
  let M := (angularAbsoluteMass d χ)^2
  let f := compactAngularDensity d χ
  let g := compactAngularDensity d h
  have hfi := density_integrable d χ hχsm
  have hgi := density_integrable d h hhsm
  have hM : 0 ≤ M := sq_nonneg _
  refine ⟨2*(∫ v, f v)+(2*M)*(∫ v, g v), add_nonneg
    (mul_nonneg (by norm_num) (integral_nonneg (compactAngularDensity_nonneg _ _)))
    (mul_nonneg (by positivity) (integral_nonneg (compactAngularDensity_nonneg _ _))), fun t => ?_⟩
  have hft : Integrable (fun v => f (v-t)) volume := hfi.comp_sub_right t
  have hmajor := (hft.const_mul 2).add (hgi.const_mul (2*M))
  have hpoint (v : Rd d) : Complex.normSq (neutralizedAngularAmplitude d χ h t v) ≤
      2*f (v-t)+(2*M)*g v := by
    let a := compactAngularAmplitude d χ (v-t)
    let b := compactAngularAmplitude d χ (-t)*compactAngularAmplitude d h v
    have hsub := pow_le_pow_left₀ (norm_nonneg (a-b)) (norm_sub_le a b) 2
    have hsq : Complex.normSq (a-b) ≤ 2*Complex.normSq a+2*Complex.normSq b := by
      simp only [Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖a‖-‖b‖)]
    have hfac : Complex.normSq (compactAngularAmplitude d χ (-t)) ≤ M := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (compactAngularAmplitude_norm_le_absoluteMass d χ (-t)) _
    have hprod := mul_le_mul_of_nonneg_right hfac (Complex.normSq_nonneg (compactAngularAmplitude d h v))
    change Complex.normSq (a-b) ≤ _
    rw [show Complex.normSq b = _ from Complex.normSq_mul _ _] at hsq
    dsimp only [f, g, a, compactAngularDensity]
    dsimp only [a] at hsq
    linarith
  have hi : Integrable (fun v => Complex.normSq (neutralizedAngularAmplitude d χ h t v)) volume :=
    hmajor.mono' (measurable_nAmp d χ h t).aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (Complex.normSq_nonneg _)]
      exact hpoint v)
  refine ⟨hi, (integral_mono hi hmajor hpoint).trans_eq ?_⟩
  change (∫ v, 2*f (v-t)+(2*M)*g v) = _
  rw [integral_add (hft.const_mul 2) (hgi.const_mul (2*M)), integral_const_mul,
    integral_const_mul, integral_sub_right_eq_self]
 


private theorem rescaled_multiplier_power (d n : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hd : 1 ≤ d) (hm : ∀ x : Rd d, angularMellinReal d 0 x * ‖x‖^n ≤ A)
    (L : ℝ) (hL : 0 < L) (k v : Rd d) :
    angularMellinReal d 0 (L⁻¹ • v) * ‖k‖^n ≤ A * (‖L • k‖ / ‖v‖)^n := by
  by_cases hv : v = 0
  · subst v
    simp only [smul_zero, angularMellinReal, angularMellinKernel_zero d
      (show (0:ℝ)<d from Nat.cast_pos.mpr (by omega)), ENNReal.toReal_top, zero_mul]
    exact mul_nonneg hA (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
  have hvp := norm_pos_iff.mpr hv
  have hx : 0 < ‖L⁻¹ • v‖ := by simp [norm_smul, hL.ne', hv]
  have hb := (le_div_iff₀ (pow_pos hx n)).mpr (hm (L⁻¹ • v))
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg _) n)).trans_eq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), abs_of_pos hL,
    mul_pow, div_pow, inv_pow]
  field_simp [hL.ne', hvp.ne']
 

private theorem ratio_power_d (r : ℝ) (hr : 0 ≤ r) (d : ℕ) :
    r^d ≤ 1 + r^(d+1) := by
  by_cases h : r ≤ 1
  · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (pow_nonneg hr _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) (Nat.le_succ _)).trans (le_add_of_nonneg_left zero_le_one)

private theorem scaled_qone_profile (d : ℕ) (χ h : C_c(Rd d, ℝ)) (t v : Rd d) :
    (‖t‖ / ‖v‖)^(d+1) * Complex.normSq (neutralizedAngularAmplitude d χ h t v) =
      ‖t‖^(d+1) * neutralizedFourierProfile d 1 χ h t v := by
  rw [neutralizedFourierProfile, ← Nat.cast_add_one, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, div_pow, div_eq_mul_inv, mul_assoc]

private theorem log_head_measurable (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (k : Rd d) :
    Measurable (fun v => angularMellinReal d 0 (L⁻¹ • v) *
      Complex.normSq (neutralizedAngularAmplitude d χ h (L • k) v)) :=
  (((measurable_angularMellinKernel d 0).ennreal_toReal).comp (measurable_const_smul L⁻¹)).mul
    (measurable_nAmp d χ h (L • k))

/-- The endpoint neutralized Mellin integrand is integrable at each fixed scale. -/
theorem logNeutralHeadProfile_integrable (d : ℕ) (hd : 1 ≤ d)
    (χ h : C_c(Rd d, ℝ)) (hh : (∫ x, h x) = 1)
    (L : ℝ) (hL : 0 < L) (k : Rd d) :
    Integrable (fun v => angularMellinReal d 0 (L⁻¹ • v) *
      Complex.normSq (neutralizedAngularAmplitude d χ h (L • k) v)) volume := by
  obtain ⟨A,hA,hb⟩ := log_mellin_bounds d hd
  let t := L • k
  have hi := (neutralizedFourierProfile_integrable d hd 1 (by norm_num) (by norm_num) χ h hh t).1
  refine (hi.const_mul (A*L^(d+1))).mono' (log_head_measurable _ _ _ _ _).aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ angularMellinReal d 0 (L⁻¹ • v) from ENNReal.toReal_nonneg) (Complex.normSq_nonneg _))]
  by_cases hv : v=0
  · subst v
    simp [t, neutralizedAngularAmplitude_zero d χ h hh, neutralizedFourierProfile]
  have hvp := norm_pos_iff.mpr hv
  have hx : 0 < ‖L⁻¹ • v‖ := by simp [norm_smul, hL.ne', hv]
  have hscalar := (le_div_iff₀ (pow_pos hx (d+1))).mpr ((hb (L⁻¹ • v)).2)
  refine (mul_le_mul_of_nonneg_right hscalar (Complex.normSq_nonneg _)).trans_eq ?_
  rw [neutralizedFourierProfile, ← Nat.cast_add_one, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), mul_pow, inv_pow,t]
  field_simp [hL.ne', hvp.ne']
 


open scoped ContDiff in
/-- Uniform near-origin and tail bounds for the neutralized logarithmic head. -/
theorem logNeutralHeadProfile_envelope (d : ℕ) (hd : 1 ≤ d)
    (χ h : C_c(Rd d, ℝ)) (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hh : (∫ x, h x) = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ k : Rd d, k ≠ 0 →
      logNeutralHeadProfile d χ h L k ≤ C*‖k‖^(-(d:ℝ)) ∧
      logNeutralHeadProfile d χ h L k ≤ C*‖k‖^(-((d:ℝ)+1)) := by
  obtain ⟨A,hA,hM⟩ := log_mellin_bounds d hd
  obtain ⟨B,hB,hq,_⟩ := neutralizedFourierF_scaled_bound_and_sharp_limit
    d hd 1 (by norm_num) (by norm_num) χ h hχsm hhsm hh
  obtain ⟨D,hD,hN⟩ := log_neutral_L2_bound d χ h hχsm hhsm
  refine ⟨A*(D+B), by positivity, fun L hL k hk => ?_⟩
  let t := L • k
  let g (v : Rd d) := angularMellinReal d 0 (L⁻¹ • v)
  let n (v : Rd d) := Complex.normSq (neutralizedAngularAmplitude d χ h t v)
  let z (v : Rd d) := ‖t‖^(d+1)*neutralizedFourierProfile d 1 χ h t v
  have hi := logNeutralHeadProfile_integrable d hd χ h hh L hL k
  have hni : Integrable n volume := (hN t).1
  have hzi : Integrable z volume :=
    ((neutralizedFourierProfile_integrable d hd 1 (by norm_num) (by norm_num) χ h hh t).1).const_mul _
  have hzbound : (∫ v, z v) ≤ B := by
    rw [show (∫ v, z v) = ‖t‖^(d+1)*neutralizedFourierF d 1 χ h t from integral_const_mul _ _]
    simpa only [← Nat.cast_add_one, Real.rpow_natCast] using hq t
  have hzpos (v : Rd d) : 0 ≤ z v := by
    rw [show z v = (‖t‖/‖v‖)^(d+1)*n v from (scaled_qone_profile d χ h t v).symm]
    exact mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _) (Complex.normSq_nonneg _)
  have hlarge (v : Rd d) : ‖k‖^(d+1) * (g v * n v) ≤ A*z v := by
    have he := mul_le_mul_of_nonneg_right
      (rescaled_multiplier_power d (d+1) A hA.le hd (fun x => (hM x).2) L hL k v)
      (Complex.normSq_nonneg (neutralizedAngularAmplitude d χ h t v))
    calc
      _ = (g v * ‖k‖^(d+1)) * n v := by ring
      _ ≤ (A * (‖t‖/‖v‖)^(d+1)) * n v := he
      _ = A*z v := by rw [mul_assoc]; exact congrArg (A * ·) (scaled_qone_profile d χ h t v)
  have hsmall (v : Rd d) : ‖k‖^d * (g v*n v) ≤ A*(n v+z v) := by
    have he := (rescaled_multiplier_power d d A hA.le hd (fun x => (hM x).1) L hL k v).trans
      (mul_le_mul_of_nonneg_left (ratio_power_d _ (div_nonneg (norm_nonneg _) (norm_nonneg _)) d) hA.le)
    calc
      _ = (g v * ‖k‖^d) * n v := by ring
      _ ≤ (A*(1+(‖t‖/‖v‖)^(d+1)))*n v :=
        mul_le_mul_of_nonneg_right he (Complex.normSq_nonneg _)
      _ = A*(n v+z v) := by rw [mul_assoc,add_mul,one_mul]; exact congrArg (fun y => A*(n v+y)) (scaled_qone_profile d χ h t v)
  have hF (m : ℕ) : ‖k‖^m*logNeutralHeadProfile d χ h L k = ∫ v, ‖k‖^m*(g v*n v) :=
    (integral_const_mul _ _).symm
  have hsmall' := integral_mono (hi.const_mul (‖k‖^d)) ((hni.add hzi).const_mul A) hsmall
  have hlarge' := integral_mono (hi.const_mul (‖k‖^(d+1))) (hzi.const_mul A) hlarge
  change (∫ v, ‖k‖^d*(g v*n v)) ≤ ∫ v, A*(n v+z v) at hsmall'
  change (∫ v, ‖k‖^(d+1)*(g v*n v)) ≤ ∫ v, A*z v at hlarge'
  rw [← hF, integral_const_mul, integral_add hni hzi] at hsmall'
  rw [← hF, integral_const_mul] at hlarge'
  have hfinal (m : ℕ) (hbound : ‖k‖^m * logNeutralHeadProfile d χ h L k ≤ A*(D+B)) :
      logNeutralHeadProfile d χ h L k ≤ A*(D+B)*‖k‖^(-(m:ℝ)) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hk) _)).mpr (by simpa only [mul_comm] using hbound)
  refine ⟨hfinal d (hsmall'.trans (mul_le_mul_of_nonneg_left (add_le_add (hN t).2 hzbound) hA.le)), ?_⟩
  rw [← Nat.cast_add_one]
  exact hfinal (d+1) (hlarge'.trans (mul_le_mul_of_nonneg_left
    (hzbound.trans (le_add_of_nonneg_left hD)) hA.le))


theorem integrable_log_polynomialTail_of_gaussianMass_bound
    (d : ℕ) (hd : 1 ≤ d) (S : Measure (Rd d)) [SFinite S]
    (C T : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hheat : ∀ τ : ℝ, 0 < τ → τ ≤ T →
      (∫⁻ k, ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2)) ∂S) ≤
        ENNReal.ofReal (C * τ ^ (-((d : ℝ) / 2)))) :
    Integrable (fun k => (1 + ‖k‖) ^ (-((d + 1 : ℕ) : ℝ))) S := by
  let r : ℝ := ((d : ℝ) - 1) / 2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (by norm_num)
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let L : ℝ → ℝ≥0∞ := fun τ =>
    ∫⁻ k, ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2)) ∂S
  let M : ℝ → ℝ := fun τ => C * (τ^(-(1/2:ℝ)) * Real.exp (-τ)) +
    (C * T ^ (-((d:ℝ)/2))) * (τ ^ r * Real.exp (-τ))
  have hweightInt : Integrable (fun τ : ℝ => τ ^ r * Real.exp (-τ)) ν := by
    simpa only [ν, IntegrableOn, show r + 1 - 1 = r by ring, mul_comm] using
      Real.GammaIntegral_convergent (show 0 < r + 1 by linarith)
  have hexpInt : Integrable (fun τ : ℝ => τ^(-(1/2:ℝ)) * Real.exp (-τ)) ν := by
    simpa only [ν, IntegrableOn, show (1/2:ℝ) - 1 = -(1/2) by norm_num, mul_comm] using
      Real.GammaIntegral_convergent (show (0 : ℝ) < 1/2 by norm_num)
  have hMInt : Integrable M ν :=
    (hexpInt.const_mul C).add (hweightInt.const_mul (C * T ^ (-((d:ℝ)/2))))
  have hM0 : ∀ᵐ τ ∂ν, 0 ≤ M τ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun τ hτ =>
      add_nonneg (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le))
        (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hT _).le)
          (mul_nonneg (Real.rpow_pos_of_pos hτ _).le (Real.exp_pos _).le))
  have hMFinite : (∫⁻ τ, ENNReal.ofReal (M τ) ∂ν) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hMInt.aestronglyMeasurable hM0).mpr hMInt
  have hglobal (τ : ℝ) (hτ : 0 < τ) :
      L τ ≤ ENNReal.ofReal (C * τ ^ (-((d:ℝ)/2)) + C * T ^ (-((d:ℝ)/2))) := by
    by_cases hsmall : τ ≤ T
    · exact (hheat τ hτ hsmall).trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_pos_of_pos hT _).le)))
    · have hTτ : T ≤ τ := (lt_of_not_ge hsmall).le
      have hmono : L τ ≤ L T := lintegral_mono (fun k =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hTτ) (sq_nonneg ‖k‖))))
      exact (hmono.trans (hheat T hT le_rfl)).trans (ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_left (mul_nonneg hC (Real.rpow_pos_of_pos hτ _).le)))
  have hweighted (τ : ℝ) (hτ : 0 < τ) :
      ENNReal.ofReal (τ ^ r * Real.exp (-τ)) * L τ ≤ ENNReal.ofReal (M τ) := by
    have hcancel : τ ^ r * τ ^ (-((d:ℝ)/2)) = τ^(-(1/2:ℝ)) := by
      rw [← Real.rpow_add hτ]; congr 1; dsimp [r]; ring
    refine (mul_le_mul_right (hglobal τ hτ) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_pos_of_pos hτ _).le (Real.exp_pos _).le)]
    congr 1
    linear_combination C * Real.exp (-τ) * hcancel
  have hdoubleFinite :
      (∫⁻ τ, ENNReal.ofReal (τ ^ r * Real.exp (-τ)) * L τ ∂ν) ≠ ∞ :=
    ne_top_of_le_ne_top hMFinite (lintegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => hweighted τ hτ))
  have hwCont : Continuous (fun τ : ℝ => τ ^ r * Real.exp (-τ)) :=
    (Real.continuous_rpow_const hr).mul continuous_id.neg.rexp
  have hGm : Measurable (fun q : ℝ × Rd d =>
      ENNReal.ofReal (q.1 ^ r * Real.exp (-q.1)) *
        ENNReal.ofReal (Real.exp (-q.1 * ‖q.2‖ ^ 2))) :=
    ((hwCont.measurable.comp measurable_fst).ennreal_ofReal).mul
      ((show Continuous (fun q : ℝ × Rd d => Real.exp (-q.1 * ‖q.2‖ ^ 2)) from
        by fun_prop).measurable.ennreal_ofReal)
  have hTonelli :
      (∫⁻ k, ∫⁻ τ, ENNReal.ofReal (τ ^ r * Real.exp (-τ)) *
          ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2)) ∂ν ∂S) =
        ∫⁻ τ, ENNReal.ofReal (τ ^ r * Real.exp (-τ)) * L τ ∂ν :=
    (lintegral_lintegral_swap (μ := ν) (ν := S)
      (f := fun τ k => ENNReal.ofReal (τ ^ r * Real.exp (-τ)) *
        ENNReal.ofReal (Real.exp (-τ * ‖k‖ ^ 2))) hGm.aemeasurable).symm.trans
      (lintegral_congr fun τ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hmixture : ENNReal.ofReal (Real.Gamma (r + 1)) *
      (∫⁻ k, ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ (-(r + 1))) ∂S) =
        ∫⁻ τ, ENNReal.ofReal (τ ^ r * Real.exp (-τ)) * L τ ∂ν :=
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans
      ((lintegral_congr fun k => (lintegral_gamma_heat_mixture r (‖k‖ ^ 2) hr
        (sq_nonneg ‖k‖)).symm).trans hTonelli)
  have hproductFinite : ENNReal.ofReal (Real.Gamma (r + 1)) *
      (∫⁻ k, ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ (-(r + 1))) ∂S) ≠ ∞ :=
    hmixture.trans_ne hdoubleFinite
  have htailFinite :
      (∫⁻ k, ENNReal.ofReal ((1 + ‖k‖ ^ 2) ^ (-(r + 1))) ∂S) ≠ ∞ := by
    intro htop
    apply hproductFinite
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr
      (Real.Gamma_pos_of_pos (show 0 < r + 1 by linarith)))]
  have hbaseCont : Continuous (fun k : Rd d => 1 + ‖k‖ ^ (2 : ℕ)) :=
    continuous_const.add (continuous_norm.pow 2)
  have htailCont : Continuous (fun k : Rd d => (1 + ‖k‖ ^ 2) ^ (-(r + 1))) :=
    hbaseCont.rpow_const (fun k => Or.inl (show 1 + ‖k‖ ^ 2 ≠ 0 from
      (show 0 < 1 + ‖k‖ ^ 2 by positivity).ne'))
  have hBesselInt : Integrable (fun k : Rd d => (1 + ‖k‖ ^ 2) ^ (-(r + 1))) S :=
    (lintegral_ofReal_ne_top_iff_integrable htailCont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun k =>
        (Real.rpow_pos_of_pos (show 0 < 1 + ‖k‖ ^ 2 by positivity) _).le))).mp htailFinite
  have hpolyCont : Continuous (fun k : Rd d => (1 + ‖k‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
    (continuous_const.add continuous_norm).rpow_const (fun k =>
      Or.inl (show 1 + ‖k‖ ≠ 0 from (show 0 < 1 + ‖k‖ by positivity).ne'))
  apply hBesselInt.mono' hpolyCont.measurable.aestronglyMeasurable
  refine Filter.Eventually.of_forall (fun k => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Real.rpow_pos_of_pos (show 0 < 1 + ‖k‖ by positivity) _).le]
  have hcompare := Real.rpow_le_rpow_of_nonpos
    (show 0 < 1 + ‖k‖ ^ 2 by positivity)
    (show 1 + ‖k‖ ^ 2 ≤ (1 + ‖k‖) ^ 2 by nlinarith [norm_nonneg k])
    (show -(r + 1) ≤ 0 by linarith)
  have hexponent : (2 : ℝ) * (-(r + 1)) = -((d + 1 : ℕ) : ℝ) := by
    norm_num [r]
    ring
  have hpower : ((1 + ‖k‖) ^ (2 : ℕ)) ^ (-(r + 1)) =
      (1 + ‖k‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast_mul (show 0 ≤ 1 + ‖k‖ by positivity) 2 (-(r + 1)),
      Nat.cast_ofNat, hexponent]
  simpa only [hpower] using hcompare


theorem measurable_logNeutralHeadProfile (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) :
    Measurable (logNeutralHeadProfile d χ h L) := by
  let F (p : Rd d × Rd d) := angularMellinReal d 0 (L⁻¹ • p.2) *
    Complex.normSq (neutralizedAngularAmplitude d χ h (L • p.1) p.2)
  have hm : Measurable F := by
    apply (((measurable_angularMellinKernel d 0).ennreal_toReal).comp
      (measurable_snd.const_smul L⁻¹)).mul
    apply Complex.continuous_normSq.measurable.comp
    exact ((measurable_compactAngularAmplitude d χ).comp
      (measurable_snd.sub (measurable_fst.const_smul L))).sub
      (((measurable_compactAngularAmplitude d χ).comp (measurable_fst.const_smul L).neg).mul
        ((measurable_compactAngularAmplitude d h).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem logNeutralHeadProfile_nonneg (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (k : Rd d) :
    0 ≤ logNeutralHeadProfile d χ h L k :=
  integral_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (Complex.normSq_nonneg _))

theorem log_spectrum_dplusone_tail (d : ℕ) (hd : 1 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤) :
    Integrable (fun k : Rd d => (1+‖k‖)^(-((d+1 : ℕ):ℝ))) (logSpectrum d P hP hW) :=
  integrable_log_polynomialTail_of_gaussianMass_bound d hd _ _ _ (by positivity) (by norm_num)
    (log_spectrum_gaussian_mass_le d P hP hW)

open scoped ContDiff in
theorem logNeutralHeadProfile_dominated_of_norm_map (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ)) (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hh : (∫ x, h x) = 1) (f : Rd d → Rd d) (hf : ∀ k, ‖f k‖ = ‖k‖) :
    ∃ G : Rd d → ℝ, Integrable G (logSpectrum d P hP hW) ∧
      ∀ L : ℝ, 0 < L → ∀ᵐ k ∂logSpectrum d P hP hW, ‖logNeutralHeadProfile d χ h L (f k)‖ ≤ G k := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C,hC,henv⟩ := logNeutralHeadProfile_envelope d hd1 χ h hχsm hhsm hh
  let E (k : Rd d) := (‖k‖^d*(1+‖k‖^d))⁻¹
  let T (k : Rd d) := (1+‖k‖)^(-((d+1 : ℕ):ℝ))
  have hE := log_spectrum_dyadic_envelope_integrable d hd P hP hW
  have hT := log_spectrum_dplusone_tail d hd1 P hP hW
  refine ⟨fun k => (2*C)*E k + (C*2^(d+1))*T k,(hE.const_mul _).add (hT.const_mul _),fun L hL => ?_⟩
  filter_upwards [log_spectrum_ae_ne_zero (by omega : 0 < d) P hP hW] with k hk
  rw [Real.norm_of_nonneg (logNeutralHeadProfile_nonneg _ _ _ _ _)]
  have hfk : f k ≠ 0 := norm_ne_zero_iff.mp ((hf k).trans_ne (norm_ne_zero_iff.mpr hk))
  have he := henv L hL (f k) hfk
  rw [hf k] at he
  have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
  by_cases hs : ‖k‖ ≤ 1
  · apply he.1.trans
    refine le_trans ?_ (le_add_of_nonneg_right ?_)
    · rw [Real.rpow_neg hr.le, Real.rpow_natCast]
      have hp := pow_pos hr d
      have hm := pow_le_one₀ hr.le hs (n := d)
      dsimp only [E]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ hp (mul_pos hp (by positivity))).mpr
      nlinarith [mul_nonneg (mul_nonneg hC.le hp.le) (sub_nonneg.mpr hm)]
    · dsimp only [T]; positivity
  · apply he.2.trans
    refine le_trans ?_ (le_add_of_nonneg_left ?_)
    · have hratio := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖k‖)
          (show 1+‖k‖ ≤ 2*‖k‖ by linarith) (d+1)
      rw [mul_pow] at hratio
      dsimp only [T]
      rw [← Nat.cast_add_one, Real.rpow_neg hr.le, Real.rpow_natCast, Real.rpow_neg (by positivity),
        Real.rpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos (by positivity) _)).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hratio hC.le
    · dsimp only [E]; positivity

open scoped ContDiff in
theorem logNeutralHeadProfile_dominated (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ)) (hχsm : ContDiff ℝ ∞ χ) (hhsm : ContDiff ℝ ∞ h)
    (hh : (∫ x, h x) = 1) :
    ∃ G : Rd d → ℝ, Integrable G (logSpectrum d P hP hW) ∧
      ∀ L : ℝ, 0 < L → ∀ᵐ k ∂logSpectrum d P hP hW, ‖logNeutralHeadProfile d χ h L k‖ ≤ G k :=
  logNeutralHeadProfile_dominated_of_norm_map d hd P hP hW χ h hχsm hhsm hh id (fun _ => rfl)


end SphericalRiesz.Localization
