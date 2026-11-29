import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Asymptotics.Lemmas



namespace SphericalEnergyAudit
open MeasureTheory Set

theorem lowMellin (s : Real) (hs : -2 < s) :
    IntegrableOn (fun u : Real => u ^ (s / 2)) (Ioo 0 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
    (by linarith)

theorem highMellin (s d : Real) (hs : s < d) :
    IntegrableOn (fun u : Real => u ^ ((s-d)/2-1)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one

theorem correctedRadial (s : Real) (hs : -2 < s) :
    IntegrableOn (fun r : Real => r ^ (s+1)) (Ioo 0 1) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2
    (by linarith)

theorem laplaceSlice (t : Real) (ht : 0 < t) :
    integral (volume.restrict (Ioi (0 : Real)))
      (fun u : Real => Real.exp (-t * u)) = 1 / t := by
  simpa only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    using integral_exp_mul_Ioi (neg_neg_of_pos ht) 0

theorem logScale (N w d : Real) (hN : 0 < N) (hw : 0 < w) :
    Real.log ((N / w) ^ (1 / d)) =
      (1 / d) * (Real.log N - Real.log w) := by
  rw [Real.log_rpow (div_pos hN hw), Real.log_div hN.ne' hw.ne']

theorem orderedLogShift (E V N t : Real) :
    (E - N * (N-1) * t) - N^2 * (V-t) =
      (E-N^2*V) + N*t := by ring

theorem logErrorQuot (x V n a b e : Real) (hn : Ne n 0) :
    (x - (V*n^2 - n*a + (e+b)*n)) / n =
      ((x-V*n^2)/n + a-b)-e :=
  (div_eq_iff hn).2 (by
    linear_combination
      -(div_mul_cancel_of_imp (a := x-V*n^2)
        (fun h => (hn h).elim)))

theorem logLittleO (E n : Nat -> Real) (V d w e : Real)
    (hn : forall j, 0 < n j)
    (h : Filter.Tendsto (fun j =>
      (E j - V*(n j)^2)/(n j) + (1/d)*Real.log (n j)
        - (1/d)*Real.log w) Filter.atTop (nhds e)) :
    Asymptotics.IsLittleO Filter.atTop (fun j =>
      E j - (V*(n j)^2 - n j*((1/d)*Real.log (n j))
        + (e + (1/d)*Real.log w)*n j)) n :=
  (Asymptotics.isLittleO_iff_tendsto
    (fun j hj => ((hn j).ne' hj).elim)).2
    (Filter.Tendsto.congr
      (fun j => (logErrorQuot (E j) V (n j)
        ((1/d)*Real.log (n j)) ((1/d)*Real.log w) e
        (hn j).ne').symm)
      (by simpa only [sub_self] using h.sub_const e))

theorem powerErrorQuot (x A p c e : Real)
    (hp : Ne p 0) (hc : Ne c 0) :
    (x-(A+e/c*p))/p = (c*((x-A)/p)-e)/c :=
  calc
    (x-(A+e/c*p))/p = (x-A)/p-e/c :=
      (div_eq_iff hp).2 (by
        linear_combination
          -(div_mul_cancel_of_imp (a := x-A)
            (fun h => (hp h).elim)))
    _ = (c*((x-A)/p)-e)/c :=
      (eq_div_iff hc).2 (by
        linear_combination
          -(div_mul_cancel_of_imp (a := e)
            (fun h => (hc h).elim)))

theorem powerLittleO (E A p : Nat -> Real) (c e : Real)
    (hp : forall j, 0 < p j) (hc : 0 < c)
    (h : Filter.Tendsto (fun j => c*((E j-A j)/p j))
      Filter.atTop (nhds e)) :
    Asymptotics.IsLittleO Filter.atTop
      (fun j => E j-(A j + e/c*p j)) p :=
  (Asymptotics.isLittleO_iff_tendsto
    (fun j hj => ((hp j).ne' hj).elim)).2
    (Filter.Tendsto.congr
      (fun j => (powerErrorQuot (E j) (A j) (p j)
        c e (hp j).ne' hc.ne').symm)
      (by simpa only [sub_self, zero_div]
          using (h.sub_const e).div_const c))

end SphericalEnergyAudit
