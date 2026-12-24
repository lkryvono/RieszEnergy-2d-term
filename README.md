# The next-order term of the Riesz energy on the sphere

This repository gives a Lean 4 proof of Theorem 1.3 of *The next-order term of the Riesz energy on the sphere* by Damien Galant, Javier Gómez-Serrano, Alexander Kaneko, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The proof covers the power-law and logarithmic kernels.

## Lean-verified main result

Let *X* be a configuration of *N* distinct points on the unit *d*-sphere. For two distinct points, let *r* denote their Euclidean chordal distance. The normalized kernel is

```math
K_s(x,y)=
\begin{cases}
\dfrac{r^{-s}}{s}, & s\ne 0,\\[4pt]
-\log r, & s=0.
\end{cases}
```

The discrete energy sums over **ordered pairs** of distinct indices. Its optimal value is the infimum over configurations of exactly *N* points.

```math
\begin{aligned}
E_s(X) &= \sum_{i\ne j} K_s(x_i,x_j),\\
\mathcal{E}_s(\mathbb{S}^d;N)
 &= \inf_{\substack{X\subset\mathbb{S}^d\\ \lvert X\rvert=N}} E_s(X).
\end{aligned}
```

Let σ<sub>d</sub> denote surface measure normalized to mass one. The total surface area and the continuous energy are

```math
\begin{aligned}
\omega_d &= \mathcal{H}^d(\mathbb{S}^d),\\
V_s(\mathbb{S}^d)
 &= \iint_{\mathbb{S}^d\times\mathbb{S}^d}
    K_s(x,y)\,d\sigma_d(x)\,d\sigma_d(y).
\end{aligned}
```

**Theorem 1.3.** For every integer *d* ≥ 2 and every real *s* with −2 < *s* < *d*, there exists a finite real coefficient *e*<sub>*s*,*d*</sub>, depending only on *s* and *d*. The following asymptotics hold as *N* tends to infinity.

**Power-law case (*s* ≠ 0).** The optimal energy satisfies

```math
\begin{aligned}
\mathcal{E}_s(\mathbb{S}^d;N)
 &= V_s(\mathbb{S}^d)N^2\\
 &\quad+\frac{e_{s,d}}{\omega_d^{s/d}}N^{1+s/d}
       +o\!\left(N^{1+s/d}\right).
\end{aligned}
```

Equivalently, the normalized remainder converges to the same coefficient.

```math
\lim_{N\to\infty}
\omega_d^{s/d}
\frac{\mathcal{E}_s(\mathbb{S}^d;N)-V_s(\mathbb{S}^d)N^2}
     {N^{1+s/d}}
=e_{s,d}.
```

**Logarithmic case (*s* = 0).** The expansion includes a term of order *N* log *N* and a linear correction.

```math
\begin{aligned}
\mathcal{E}_0(\mathbb{S}^d;N)
 &= V_0(\mathbb{S}^d)N^2-\frac{N}{d}\log N\\
 &\quad+\left(e_{0,d}+\frac{\log\omega_d}{d}\right)N+o(N).
\end{aligned}
```

The formal statement and proof are in [`SphericalRiesz.theorem_1_1`](Showcase.lean). The same file gives `SphericalRiesz.logarithmic_limit`, which identifies the normalized logarithmic limit with the stationary coefficient in the proof.

**Axiom dependencies.** The verified theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The audit checks both the theorem's type and this axiom bound. [Verify.lean](Verify.lean)

## Build and verification

### Lean entry points

| File | Purpose |
| --- | --- |
| [Showcase.lean](Showcase.lean) | Public statement and proof of Theorem 1.3, with both exponent cases. |
| [Riesz/SphericalEnergy.lean](Riesz/SphericalEnergy.lean) | Definitions of the sphere, kernel, surface measures, and discrete and continuous energies. |
| [Riesz/PowerLimit.lean](Riesz/PowerLimit.lean) | Power-law expansion and normalized limit in the public energy convention. |
| [Riesz/Logarithmic/Convergence.lean](Riesz/Logarithmic/Convergence.lean) | Derives logarithmic convergence from the stationary lower bound and the cube comparison proved in [ReverseComparison.lean](Riesz/Logarithmic/ReverseComparison.lean). |
| [Verify.lean](Verify.lean) | Checks that the public proof has the precise manuscript statement and only the three allowed axioms. |

Import the proved theorem in another Lean file with

```lean
import Showcase

#check SphericalRiesz.theorem_1_1
```

### Build

Install Git and [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
lake exe cache get
lake build
```

The default build includes the theorem and its audit. The project uses Lean `v4.32.2` and Mathlib commit `905b95818eb32af7874a58b427f50c1711a5e96c`. The transitive dependency revisions are recorded in [lake-manifest.json](lake-manifest.json).

To display the axiom report again, run

```sh
lake env lean Verify.lean
```

### Repository layout

| Directory | Contents |
| --- | --- |
| [Riesz/Analysis/](Riesz/Analysis/) | Gaussian integrals, Fourier transforms, and spectral estimates. |
| [Riesz/Asymptotics/](Riesz/Asymptotics/) | Local limits and second-order energy bounds for the power-law kernels. |
| [Riesz/Configuration/](Riesz/Configuration/) | Counting configurations, probability laws, compactness, and pair measures. |
| [Riesz/Geometry/](Riesz/Geometry/) | Spherical harmonics, rotations, area measures, and coordinate charts. |
| [Riesz/Logarithmic/](Riesz/Logarithmic/) | Logarithmic energy, neutral localization in cubes, and convergence on the sphere. |
| [Riesz/Negative/](Riesz/Negative/) | Balanced cube configurations, rounding, and transport for negative exponents. |
| [Riesz/Stationary/](Riesz/Stationary/) | Stationary point processes and their Gaussian and spectral energies. |

### Reused source notices

The power-law branch builds on the [earlier Riesz energy formalization](https://github.com/lkryvono/RieszEnergy-2d-term). The three modules in [Riesz/Analysis/Bochner/](Riesz/Analysis/Bochner/) retain the copyright notices and Apache 2.0 license from [Michael R. Douglas's Bochner formalization](https://github.com/mrdouglasny/bochner/tree/58405ecd328cf8383a1c0b53d37605fe61a0b3f6). [Bochner license](Riesz/Analysis/Bochner/LICENSE)
