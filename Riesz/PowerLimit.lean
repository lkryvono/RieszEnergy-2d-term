import Riesz.SphericalEnergy
import Riesz.Geometry.SphericalArea
import Riesz.Asymptotics.VerifiedMain

noncomputable section

open MeasureTheory Filter Riesz.Geometry
open scoped ENNReal Topology Asymptotics

namespace SphericalRiesz

theorem omega_eq (d : ℕ) : ω d = RieszShowcase.omega d := by
  have h := Riesz.Asymptotics.omega_pos d
  exact (congrArg ENNReal.toReal (unitSphere_toSphere_mass d)).trans
    (ENNReal.toReal_ofReal h.le)

theorem sigma_eq_problem1 (d : ℕ) : σ d = Problem1.sigma d := by
  apply (problem1SphereIsometryEquiv d).symm.toHomeomorph.measurableEmbedding.map_injective
  change (((volume : Measure (Ambient d)).toSphere Set.univ)⁻¹ •
    (volume : Measure (Ambient d)).toSphere).map (problem1SphereIsometryEquiv d).symm =
    sphericalMeasure d
  rw [Measure.map_smul, unitSphere_toSphere_mass, unitSphere_toSphere_map_eq, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Riesz.Asymptotics.omega_pos d)).ne'
      ENNReal.ofReal_ne_top, one_smul]

theorem kernel_eq_problem1 {d : ℕ} (s : ℝ) (x y : Sphere d) :
    K s x y = Problem1.kernel d s x y := by
  have hd : dist x y = ‖x.val - y.val‖ := dist_eq_norm x.val y.val
  by_cases hxy : x = y <;> by_cases hs : s = 0 <;>
    simp [K, Problem1.kernel, ← hd, dist_eq_zero, hxy, hs, div_eq_mul_inv, mul_comm]

theorem continuous_eq_problem1 (d : ℕ) (s : ℝ) (hd : 2 ≤ d) (hs : s < (d : ℝ)) :
    V d s = Problem1.continuousEnergy d s := by
  simp [V, sigma_eq_problem1, kernel_eq_problem1, Problem1.continuous_energy_center d hd s hs]

theorem energy_eq_problem1 {d N : ℕ} (s : ℝ) (X : Fin N ↪ Sphere d) :
    energy s X = Problem1.finiteEnergy s X := by
  classical
  unfold energy Problem1.finiteEnergy
  apply Finset.sum_congr rfl
  intro i _
  let f := fun j => if i = j then (0 : ℝ) else Problem1.kernel d s (X i) (X j)
  calc
    _ = ∑ j ∈ Finset.univ.erase i, f j := Finset.sum_congr rfl (fun j hj => by
      simp only [f, if_neg (Finset.ne_of_mem_erase hj).symm, kernel_eq_problem1])
    _ = ∑ j, f j := by simpa only [f, if_pos rfl, add_zero] using
        Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
    _ = (∑ j, if i = j then 0 else Problem1.kernel d s (X i) (X j)) := rfl
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

theorem optimal_eq_problem1 (d : ℕ) (s : ℝ) (N : ℕ) :
    𝓔 d s N = Problem1.minEnergy d s N := by
  apply congrArg sInf
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, x.injective⟩, energy_eq_problem1 s x⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨x, hx⟩, energy_eq_problem1 s ⟨x, hx⟩⟩

theorem optimal_eq_power (d : ℕ) (s : ℝ) (N : ℕ) (hs : s ≠ 0) :
    𝓔 d s N = RieszShowcase.E_K d s N := by
  rw [optimal_eq_problem1]
  apply congrArg sInf
  change Problem1.energyValueSet d s N = Set.range (Riesz.Energy.kernelEnergy d s N)
  ext a
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    let y : RieszShowcase.SphereConfiguration d N :=
      ⟨fun i => (problem1SphereEquiv d).symm (x i), (problem1SphereEquiv d).symm.injective.comp hx⟩
    refine ⟨y, ?_⟩
    simpa only [y, Equiv.apply_symm_apply] using (problem1FiniteEnergy_eq d N s hs y).symm
  · rintro ⟨y, rfl⟩
    exact ⟨⟨fun i => problem1SphereEquiv d (y.val i),
      (problem1SphereEquiv d).injective.comp y.property⟩, (problem1FiniteEnergy_eq d N s hs y).symm⟩

theorem theorem_1_1_nonzero (d : ℕ) (s : ℝ)
    (hd : 2 ≤ d) (hs_lower : -2 < s) (hs_upper : s < (d : ℝ)) (hs : s ≠ 0) :
    ∃ e : ℝ,
      ((fun N : ℕ =>
        𝓔 d s N - (V d s * (N : ℝ) ^ 2 +
          e / (ω d) ^ (s / d) * (N : ℝ) ^ (1 + s / d)))
        =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 + s / d))) ∧
      Tendsto (fun N : ℕ => (ω d) ^ (s / d) * (𝓔 d s N - V d s * (N : ℝ) ^ 2) /
        (N : ℝ) ^ (1 + s / d)) atTop (𝓝 e) := by
  have h := (Riesz.Asymptotics.analyticClaims_of_range d s hd hs_lower hs_upper hs).normalizedLimit
  have harea := Riesz.Asymptotics.omega_pos d
  let c := (RieszShowcase.omega d) ^ (s / d)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos harea _).ne'
  have hcoef : (RieszShowcase.omega d) ^ (-s / (d : ℝ)) * RieszShowcase.e d s =
      RieszShowcase.e d s / c := by
    simp [c, Real.rpow_neg harea.le, div_eq_mul_inv, mul_comm]
  rw [hcoef] at h
  refine ⟨RieszShowcase.e d s, ?_⟩
  simp only [omega_eq, optimal_eq_power d s _ hs, continuous_eq_problem1 d s hd hs_upper,
    problem1ContinuousEnergy_eq d hd s hs_upper hs]
  constructor
  · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact fun hz => ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne' hz).elim
    · apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from
        (sub_self (RieszShowcase.e d s / c)) ▸ h.sub_const (RieszShowcase.e d s / c)).congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hp : (N : ℝ) ^ (1 + s / d) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne'
      change _ - RieszShowcase.e d s / c = (_ - (_ + RieszShowcase.e d s / c * _)) / _
      field_simp [hp, hc]
      ring
  · simpa only [mul_div_cancel₀ _ hc, ← mul_div_assoc] using h.const_mul c

end SphericalRiesz
