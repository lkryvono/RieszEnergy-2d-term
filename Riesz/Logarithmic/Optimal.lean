import Riesz.Logarithmic.Lower
import Riesz.Logarithmic.Assembly
import Riesz.Logarithmic.Stationary

/-! Infima of finite logarithmic energies in the positive Gaussian normalization. -/

noncomputable section

open MeasureTheory Filter Riesz.Geometry Riesz.Asymptotics
open scoped ENNReal Topology

namespace SphericalRiesz

def logConfigurationEquiv (d N : ℕ) :
    (Fin N ↪ Sphere d) ≃ RieszShowcase.SphereConfiguration d N where
  toFun x := ⟨fun i => (problem1SphereEquiv d).symm (x i),
    (problem1SphereEquiv d).symm.injective.comp x.injective⟩
  invFun x := ⟨fun i => problem1SphereEquiv d (x.val i),
    (problem1SphereEquiv d).injective.comp x.property⟩
  left_inv x := Function.Embedding.ext fun i => (problem1SphereEquiv d).apply_symm_apply (x i)
  right_inv x := Subtype.ext (funext fun i => (problem1SphereEquiv d).symm_apply_apply (x.val i))

theorem eventually_log_optimal_identity (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ N : ℕ in atTop, logSphericalInf d N ≠ ⊤ ∧
      logNormalizedEnergy d N = (1 / 2 : ℝ) * ((logSphericalInf d N).toReal +
        ∫ u in Set.Ioi (0 : ℝ), logReference (sphericalGaussianBackground d N) u) := by
  filter_upwards [eventually_log_spherical_raw_identity d hd, eventually_gt_atTop 0]
    with N h hN
  let e := logConfigurationEquiv d N
  let m (X : Fin N ↪ Sphere d) := logSphericalMass d N (e X).val
  obtain ⟨x₀, hx₀⟩ := Problem1.exists_injective_configuration d hd N
  letI : Nonempty (Fin N ↪ Sphere d) := ⟨⟨x₀, hx₀⟩⟩
  have hInf : (⨅ X, m X) = logSphericalInf d N := by
    refine le_antisymm (le_iInf fun y => ?_) (le_iInf fun X => ?_)
    · simpa only [m, Equiv.apply_symm_apply] using iInf_le m (e.symm y)
    · exact iInf_le (fun y : RieszShowcase.SphereConfiguration d N => logSphericalMass d N y.val) (e X)
  have hfin : ∀ X, m X ≠ ⊤ := fun X => (h X).1
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c := ∫ u in Set.Ioi (0 : ℝ), logReference (sphericalGaussianBackground d N) u
  let A : ℝ ≃o ℝ := ((OrderIso.subRight ((N : ℝ)^2 * V d 0)).trans
    (OrderIso.divRight₀ _ hn)).trans (OrderIso.addRight (Real.log (sphericalRadius d N)))
  let B : ℝ ≃o ℝ := (OrderIso.addRight c).trans (OrderIso.mulLeft₀ (1/2) (by norm_num))
  have he (X : Fin N ↪ Sphere d) : A (energy 0 X) = B (m X).toReal := (h X).2
  have hBE : BddBelow (Set.range (fun X : Fin N ↪ Sphere d => energy 0 X)) := by
    obtain ⟨b, hb⟩ := (Problem1.energyValueSet_bddBelow d N 0).2
    refine ⟨b, ?_⟩
    rintro _ ⟨X, rfl⟩
    exact hb ⟨⟨X, X.injective⟩, energy_eq_problem1 0 X⟩
  have hBM : BddBelow (Set.range (fun X => (m X).toReal)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨X, rfl⟩
    exact ENNReal.toReal_nonneg
  have hr : Real.log (sphericalRadius d N) = Real.log N / d - Real.log (ω d) / d := by
    rw [sphericalRadius, omega_eq, Real.log_rpow (div_pos hn (sphericalArea_pos d)),
      Real.log_div hn.ne' (sphericalArea_pos d).ne']
    ring
  rw [← hInf]
  refine ⟨ne_top_of_le_ne_top (hfin ⟨x₀, hx₀⟩) (iInf_le _ _), ?_⟩
  have hL : logNormalizedEnergy d N = A (⨅ X : Fin N ↪ Sphere d, energy 0 X) := by
    change _ = (𝓔 d 0 N - (N : ℝ)^2 * V d 0) / N + Real.log (sphericalRadius d N)
    rw [logNormalizedEnergy, hr]
    ring
  rw [hL, A.map_ciInf hBE, ENNReal.toReal_iInf hfin]
  change _ = B (⨅ X, (m X).toReal)
  rw [B.map_ciInf hBM]
  exact iInf_congr he

/-- The real stationary coefficient after restoring the finite Gaussian reference. -/
def logStationaryCoefficient (d : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((logStationaryInf d).toReal +
    ∫ u in Set.Ioi (0 : ℝ), logReference (RieszShowcase.B d) u)

/-- Every real threshold strictly below the stationary coefficient bounds the
normalized optimal energies from below for all sufficiently large counts. -/
theorem eventually_lt_logNormalizedEnergy (d : ℕ) (hd : 2 ≤ d)
    (a : ℝ) (ha : a < logStationaryCoefficient d) :
    ∀ᶠ N : ℕ in atTop, a < logNormalizedEnergy d N := by
  let S := (logStationaryInf d).toReal
  let R := ∫ u in Set.Ioi (0 : ℝ), logReference (RieszShowcase.B d) u
  let δ := logStationaryCoefficient d - a
  have hδ : 0 < δ := sub_pos.mpr ha
  have hmass : ∀ᶠ N : ℕ in atTop, S - δ ≤ (logSphericalInf d N).toReal := by
    by_cases hn : 0 ≤ S - δ
    · have hb : ENNReal.ofReal (S - δ) < logStationaryInf d :=
        (ENNReal.ofReal_lt_iff_lt_toReal hn (logStationaryInf_lt_top d hd).ne).2
          (sub_lt_self _ hδ)
      have he := eventually_lt_of_lt_liminf
        (hb.trans_le (logStationaryInf_le_liminf_logSphericalInf d hd))
      filter_upwards [eventually_log_optimal_identity d hd, he] with N hN hgt
      exact (ENNReal.ofReal_le_iff_le_toReal hN.1).1 hgt.le
    · exact Eventually.of_forall fun N => (le_of_not_ge hn).trans ENNReal.toReal_nonneg
  have href := (tendsto_integral_logReference d hd).eventually
    (lt_mem_nhds (sub_lt_self R hδ))
  filter_upwards [hmass, href, eventually_log_optimal_identity d hd] with N hm hr hN
  rw [hN.2]
  change R - δ < _ at hr
  have hc : logStationaryCoefficient d = (1/2 : ℝ) * (S + R) := rfl
  dsimp only [δ] at hr hm
  linarith

/-- Real liminf form under the upper coboundedness required for real liminf. -/
theorem logStationaryCoefficient_le_liminf (d : ℕ) (hd : 2 ≤ d)
    (hb : atTop.IsCoboundedUnder (· ≥ ·) (logNormalizedEnergy d)) :
    logStationaryCoefficient d ≤ atTop.liminf (logNormalizedEnergy d) := by
  apply (le_liminf_iff hb ?_).2 (eventually_lt_logNormalizedEnergy d hd)
  exact ⟨_, ((eventually_lt_logNormalizedEnergy d hd (logStationaryCoefficient d - 1)
    (sub_lt_self _ zero_lt_one)).mono fun _ h => h.le)⟩

/-- The upper bound on the raw positive Gaussian infimum suffices for the
full real limit in the manuscript's normalization. -/
theorem log_limit_of_spherical_limsup (d : ℕ) (hd : 2 ≤ d)
    (hu : atTop.limsup (logSphericalInf d) ≤ logStationaryInf d) :
    Tendsto (logNormalizedEnergy d) atTop (𝓝 (logStationaryCoefficient d)) := by
  have h := tendsto_of_le_liminf_of_limsup_le
    (logStationaryInf_le_liminf_logSphericalInf d hd) hu
  have hr := (ENNReal.tendsto_toReal (logStationaryInf_lt_top d hd).ne).comp h
  exact ((hr.add (tendsto_integral_logReference d hd)).const_mul (1 / 2 : ℝ)).congr'
    ((eventually_log_optimal_identity d hd).mono fun _ hN => hN.2.symm)

end SphericalRiesz
