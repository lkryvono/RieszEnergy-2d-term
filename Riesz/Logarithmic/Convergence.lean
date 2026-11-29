import Riesz.Logarithmic.Optimal
import Riesz.Logarithmic.Packing

noncomputable section
open Filter
open scoped Topology

namespace SphericalRiesz

/-- Matching the upper cube coefficient to the stationary lower coefficient
gives convergence through all natural point counts, in the paper's normalization. -/
theorem logarithmic_limit_of_cube_comparison (d : ℕ) (hd : 2 ≤ d)
    (hc : LogCube.bStar d ≤ logStationaryCoefficient d) :
    Tendsto (logNormalizedEnergy d) atTop (𝓝 (logStationaryCoefficient d)) := by
  exact tendsto_order.mpr ⟨eventually_lt_logNormalizedEnergy d hd, fun b hb =>
    LogTransport.eventually_log_energy_lt_of_bStar_lt d hd b (hc.trans_lt hb)⟩

end SphericalRiesz
