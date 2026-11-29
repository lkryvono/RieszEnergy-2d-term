import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Second-order optimal energy on the sphere (Theorem 1.1)

The sphere carries Euclidean chordal distance. The sum counts both orders
of each pair. In the theorem, `=o[atTop]` is little-o as the natural number
`N` tends to infinity, so its value at `N = 0` plays no role.
-/

noncomputable section

open Filter MeasureTheory
open scoped Asymptotics Topology

namespace SphericalRiesz

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))
abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : Ambient d) 1)

/-- Euclidean surface area: on a patch it equals (d + 1) times the
Lebesgue volume of its cone inside the unit ball. -/
def area (d : ℕ) : Measure (Sphere d) :=
  (volume : Measure (Ambient d)).toSphere

/-- Total surface area of the unit d-sphere. -/
def ω (d : ℕ) : ℝ := (area d).real Set.univ

/-- Surface measure normalized to mass one. -/
def σ (d : ℕ) : Measure (Sphere d) :=
  ((area d) Set.univ)⁻¹ • area d

/-- The normalized Riesz or logarithmic kernel, set to zero on the diagonal. -/
def K {d : ℕ} (s : ℝ) (x y : Sphere d) : ℝ :=
  let r := ‖x.val - y.val‖
  if r = 0 then 0 else if s = 0 then -Real.log r else r ^ (-s) / s

/-- Continuous energy of the uniform probability measure on the sphere. -/
def V (d : ℕ) (s : ℝ) : ℝ :=
  ∫ x, ∫ y, K s x y ∂(σ d) ∂(σ d)

/-- An embedding labels N distinct points. Each i interacts with every j ≠ i. -/
def energy {d N : ℕ} (s : ℝ) (X : Fin N ↪ Sphere d) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K s (X i) (X j)

/-- Optimal N-point energy. The paper proves that this infimum is attained. -/
def 𝓔 (d : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  sInf (Set.range fun X : Fin N ↪ Sphere d => energy s X)

end SphericalRiesz
