import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Dyadic subsequence with logarithmic gain in the neutral localization estimate. -/
open Filter
open scoped Topology

namespace SphericalRiesz.Localization

/-- Discrepancy variance per unit volume on the dyadic cube of side `2^j`. -/
noncomputable def dyadicVarianceDensity (d : ℕ) (V : ℕ → ℝ) (j : ℕ) : ℝ :=
  V (2 ^ j) / ((2 : ℝ) ^ j) ^ d

theorem exists_subsequence_log_gain (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hs : Summable a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => (φ k : ℝ) * a (φ k)) atTop (𝓝 0) := by
  apply Filter.subseq_tendsto_of_neBot (u := fun j : ℕ => (j : ℝ) * a j)
  apply Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr
  intro ε hε
  by_contra h
  have he : ∀ᶠ n : ℕ in atTop, ε ≤ (n : ℝ) * a n := by
    filter_upwards [not_frequently.mp h] with n hn
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha n)), not_lt] using hn
  apply Real.not_summable_natCast_inv
  apply (summable_mul_left_iff hε.ne').mp
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  rw [Real.norm_of_nonneg (mul_nonneg hε.le (inv_nonneg.mpr (Nat.cast_nonneg n))),
    ← div_eq_mul_inv]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hnpos : 0 < (n : ℝ))).2 (by simpa [mul_comm] using hn)


/-- At the logarithmic endpoint the full dyadic sequence loses its volume-order
variance, and a subsequence still does so after multiplication by the logarithm. -/
theorem dyadic_log_variance (d : ℕ) (V : ℕ → ℝ) (hV : ∀ n, 0 ≤ V n)
    (h : Summable (dyadicVarianceDensity d V)) :
    Tendsto (dyadicVarianceDensity d V) atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => V (2 ^ φ k) * Real.log ((2 : ℝ) ^ φ k) /
          ((2 : ℝ) ^ φ k) ^ d) atTop (𝓝 0) := by
  refine ⟨h.tendsto_atTop_zero, ?_⟩
  obtain ⟨φ, hφ, hlim⟩ := exists_subsequence_log_gain (dyadicVarianceDensity d V)
    (fun j => div_nonneg (hV _) (by positivity)) h
  refine ⟨φ, hφ, ?_⟩
  convert hlim.mul_const (Real.log 2) using 1
  · ext k
    rw [Real.log_pow]
    unfold dyadicVarianceDensity
    ring
  · simp


/-- The entropy cost of the exceptional branch is negligible when its density
and its logarithmically weighted density vanish (paper, equation neg-pm-log). -/
theorem rareEventEntropy {m p : ℕ → ℝ} (d : ℕ) (hm : ∀ n, m n ≠ 0)
    (hy : Tendsto (fun n => (m n) ^ d * p n) atTop (𝓝 0))
    (hlog : Tendsto (fun n => (m n) ^ d * p n * Real.log (m n)) atTop (𝓝 0)) :
    Tendsto (fun n => (m n) ^ d * p n * (1 + Real.log (1 / p n))) atTop (𝓝 0) := by
  let y := fun n => (m n) ^ d * p n
  have hylog : Tendsto (fun n => y n * Real.log (y n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, y, zero_mul] using
      (Real.continuous_mul_log.tendsto (0 : ℝ)).comp hy
  have heq : (fun n => (m n) ^ d * p n * (1 + Real.log (1 / p n))) =
      (fun n => y n - y n * Real.log (y n) + (y n * Real.log (m n)) * d) := by
    funext n
    by_cases hp : p n = 0
    · simp [y, hp]
    · simp only [y, Real.log_mul (pow_ne_zero d (hm n)) hp, Real.log_pow,
        one_div, Real.log_inv]
      ring
  rw [heq]
  simpa only [sub_zero, zero_mul, add_zero] using (hy.sub hylog).add (hlog.mul_const (d : ℝ))


/-- The probability estimate for the exceptional repair branch yields both
costs needed by the cube comparison along the selected scales. -/
theorem repair_costs_of_variance {m V p : ℕ → ℝ} (d : ℕ) (C : ℝ)
    (hm : ∀ n, 1 ≤ m n) (hp : ∀ n, 0 ≤ p n)
    (hbound : ∀ n, p n ≤ C * V n / ((m n) ^ d) ^ 2)
    (hv : Tendsto (fun n => V n / (m n) ^ d) atTop (𝓝 0))
    (hl : Tendsto (fun n => V n * Real.log (m n) / (m n) ^ d) atTop (𝓝 0)) :
    Tendsto (fun n => (m n) ^ d * p n * Real.log (m n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (m n) ^ d * p n * (1 + Real.log (1 / p n))) atTop (𝓝 0) := by
  have hmpos (n : ℕ) : 0 < m n := lt_of_lt_of_le zero_lt_one (hm n)
  have hpow (n : ℕ) : 0 < (m n) ^ d := pow_pos (hmpos n) d
  have hbase (n : ℕ) : (m n) ^ d * p n ≤ C * (V n / (m n) ^ d) := by
    calc
      (m n) ^ d * p n ≤ (m n) ^ d * (C * V n / ((m n) ^ d) ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound n) (hpow n).le
      _ = _ := by field_simp
  have hy : Tendsto (fun n => (m n) ^ d * p n) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (hpow n).le (hp n)) hbase
      (by simpa only [mul_zero] using hv.const_mul C)
  have hylog : Tendsto (fun n => (m n) ^ d * p n * Real.log (m n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (mul_nonneg (hpow n).le (hp n))
      (Real.log_nonneg (hm n)))
    · intro n
      calc
        _ ≤ (C * (V n / m n ^ d)) * Real.log (m n) :=
          mul_le_mul_of_nonneg_right (hbase n) (Real.log_nonneg (hm n))
        _ = C * (V n * Real.log (m n) / m n ^ d) := by ring
    · simpa only [mul_zero] using hl.const_mul C
  exact ⟨hylog, rareEventEntropy d (fun n => (hmpos n).ne') hy hylog⟩

end SphericalRiesz.Localization
