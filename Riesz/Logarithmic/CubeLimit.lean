import Riesz.Logarithmic.GridLaw

/-! # Thermodynamic limit of the balanced logarithmic cube energy -/

noncomputable section
open MeasureTheory Filter RieszShowcase
open scoped Topology ENNReal

namespace SphericalRiesz.LogCube

/-- The corrected stationary infimum is a uniform real lower bound. -/
def stationaryLower (d : ℕ) : ℝ :=
  (1/2:ℝ) * ((Riesz.Asymptotics.logStationaryInf d).toReal +
    ∫ t in Set.Ioi (0:ℝ), SphericalRiesz.logReference (B d) t)

theorem log_cube_stability (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m) {r : ℝ}
    (hr : r ∈ energyValues d m) : stationaryLower d * (m:ℝ)^d ≤ r :=
  (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d)).mp
    (stationary_le_cube_density d m hd hm hr)

theorem log_cube_density_tendsto (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun M : ℕ => bLog d M / (M:ℝ)^d) atTop (𝓝 (bStar d)) :=
  density_limit_of_stability d hd (fun m hm _ => log_cube_stability d m hd hm)

/-- The cube coefficient lies between the corrected stationary infimum and
the exactly computed cost of one uniform point in the unit cube. -/
theorem bStar_bounds (d : ℕ) (hd : 2 ≤ d) : stationaryLower d ≤ bStar d ∧ bStar d ≤ unitCost d := by
  have hlow : stationaryLower d ∈ lowerBounds (densityValues d (bLog d)) := by
    rintro _ ⟨m,hm,rfl⟩
    apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m) d)).mpr
    apply le_csInf ⟨_,unit_tiling_mem d m hd⟩
    exact fun r hr => log_cube_stability d m hd hm hr
  have hu : unitCost d ∈ densityValues d (bLog d) :=
    ⟨1,le_rfl,by simp only [bLog_one d hd, Nat.cast_one, one_pow, div_one]⟩
  exact ⟨le_csInf ⟨_,hu⟩ hlow, csInf_le ⟨_,hlow⟩ hu⟩

/-- Every positive tolerance admits a single finite-cost balanced cell law
whose energy density is within that tolerance of the coefficient. -/
theorem exists_cost_lt_bStar_add (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ r ∈ energyValues d m, r / (m:ℝ)^d < bStar d + ε := by
  have ht := (log_cube_density_tendsto d hd).eventually
    (gt_mem_nhds (show bStar d < bStar d + ε from lt_add_of_pos_right _ hε))
  obtain ⟨m,hm,htm⟩ := ((eventually_gt_atTop (0 : ℕ)).and ht).exists
  have hpow := pow_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m) d
  obtain ⟨r,hr,hlt⟩ := (csInf_lt_iff (energyValues_bddBelow d m hd)
    ⟨_,unit_tiling_mem d m hd⟩).mp ((div_lt_iff₀ hpow).mp htm)
  exact ⟨m,hm,r,hr,(div_lt_iff₀ hpow).mpr hlt⟩



end SphericalRiesz.LogCube
