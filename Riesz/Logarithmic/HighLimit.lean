import Riesz.Logarithmic.HighPhysical
import Riesz.Logarithmic.HighExpand
import Riesz.Logarithmic.WindowCost

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Configuration Riesz.Stationary Riesz.Asymptotics
open scoped ENNReal Topology Classical CompactlySupported
namespace SphericalRiesz.Localization

private theorem integrate_six {α : Type*} [MeasurableSpace α] (m : Measure α)
    (f g h p q r : α → ℝ) (c : ℝ)
    (hf : Integrable f m) (hg : Integrable g m) (hh : Integrable h m)
    (hp : Integrable p m) (hq : Integrable q m) (hr : Integrable r m) :
    (∫ x, (f x - 2*g x + h x - 2*c*(p x-q x) + c^2*r x) ∂m) =
      ((∫ x, f x ∂m) - 2*(∫ x, g x ∂m) + (∫ x, h x ∂m) -
        2*c*((∫ x,p x ∂m)-(∫ x,q x ∂m)) + c^2*(∫ x,r x ∂m)) := by
  have hfg : Integrable (fun x => f x - 2*g x) m := hf.sub (hg.const_mul 2)
  have ha : Integrable (fun x => f x - 2*g x + h x) m := hfg.add hh
  have hpq : Integrable (fun x => p x-q x) m := hp.sub hq
  have hb : Integrable (fun x => f x - 2*g x + h x - 2*c*(p x-q x)) m := ha.sub (hpq.const_mul _)
  rw [integral_add hb (hr.const_mul _), integral_sub ha (hpq.const_mul _), integral_add hfg hh,
    integral_sub hf (hg.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub hp hq]

theorem logWindowHigh_eq_expansion (d : ℕ) (hd : 0 < d) (P : ConfigurationLaw d) (hP : Admissible d P)
    (hW : logStationaryMass d P ≠ ∞)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (L : ℝ) (hL : 0 < L) :
    logWindowHigh d χ h L hL =ᵐ[countingLawOfSimple d P] highPhysicalExpansion d χ h L hL := by
  let φ := angularScaledCompactWindow d χ L hL
  let ψ := logCorrectionDensity d h L hL
  let b := cutoffMeasure d volume φ
  let c := cutoffMeasure d volume ψ
  have hc (μ : FiniteMeasure (Rd d)) : highLogCross d μ c ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (highLogKernelMass_ne_top d hd)))
      (highLogCross_le d μ c _ (logCorrectionDensity_measure_le d h L hL))
  obtain ⟨hf,hbg,_,_⟩ := highBaseEnergy_expected d hd P hP hW χ hχ L hL
  filter_upwards [hf, countingLawOfSimple_ae_simple_of_admissible d P hP] with η hfin hs
  let a := cutoffMeasure d η.val φ
  let D := logWindowDiscrepancy d χ L η
  let F := fun u => (heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) u).toReal / u
  let G := fun u => (heatCross d η.val volume (compactGaussianWindowKernel d φ) u).toReal / u
  let H := fun u => (heatCross d volume volume (compactGaussianWindowKernel d φ) u).toReal / u
  let C := fun (μ : FiniteMeasure (Rd d)) u => (heatCross d μ c (baseGauss d) u).toReal / u
  have hb (μ : FiniteMeasure (Rd d)) := highCross_integral d μ c (hc μ)
  have hF := offHigh_integral d η φ hfin.1
  have hG := mixedHigh_integral d η.val φ hfin.2
  have hH := mixedHigh_integral d volume φ hbg
  have heq : (fun u => (logWindowHeat d χ h L hL η u - logWindowDiagonal d χ L hL η)/u)
      =ᵐ[volume.restrict (Set.Ioi (1:ℝ))]
      (fun u => F u - 2*G u + H u - 2*D*(C a u-C b u) + D^2*C c u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have he := actualWindow_gaussian_minus_diagonal d χ h hχ L hL η hs t (zero_lt_one.trans ht)
    change logWindowHeat d χ h L hL η t - logWindowDiagonal d χ L hL η =
      (heatCross d η.val η.val (offSiteGaussianWindowKernel d φ) t).toReal -
        2*(heatCross d η.val volume (compactGaussianWindowKernel d φ) t).toReal +
        (heatCross d volume volume (compactGaussianWindowKernel d φ) t).toReal -
        2*D*((heatCross d a c (baseGauss d) t).toReal - (heatCross d b c (baseGauss d) t).toReal) +
        D^2 * (heatCross d c c (baseGauss d) t).toReal at he
    rw [he]
    dsimp only [F,G,H,C]
    ring
  rw [logWindowHigh, integral_congr_ae heq, integrate_six _ F G H (C a) (C b) (C c) D hF.1 hG.1 hH.1
    (hb a).1 (hb b).1 (hb c).1]
  dsimp only [F,G,H,C]
  rw [hF.2,hG.2,hH.2,(hb a).2,(hb b).2,(hb c).2]
  unfold highPhysicalExpansion highBaseEnergy actualHighNeutralCorrection highNeutralCorrection
  dsimp only [φ,ψ,a,b,c,D]
  ring

theorem logHighPhysical_integrable (d : ℕ) (hd : 0 < d) (P : ConfigurationLaw d) (hP : Admissible d P)
    (hW : logStationaryMass d P ≠ ∞) (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x)
    (hh : ∀ x, 0 ≤ h x) (hunit : (∫ x, h x) = 1) (L : ℝ) (hL : 1 ≤ L) :
    Integrable (logWindowHigh d χ h L (zero_lt_one.trans_le hL)) (countingLawOfSimple d P) :=
  (((highBaseEnergy_expected d hd P hP hW χ hχ L (zero_lt_one.trans_le hL)).2.2.1).add
    (integral_abs_actualHighNeutralCorrection_le d hd P hP χ h hχ hh hunit L hL).1).congr
      (logWindowHigh_eq_expansion d hd P hP hW χ h hχ L _).symm

open scoped ContDiff in
theorem logHighPhysical_tendsto (d : ℕ) (hd : 2 ≤ d)
    (P : ConfigurationLaw d) (hP : Admissible d P) (hW : W d 0 P ≠ ⊤)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hh : ∀ x, 0 ≤ h x)
    (hχsm : ContDiff ℝ ∞ χ) (hunit : (∫ x, h x) = 1) :
    Tendsto (fun j : ℕ => (∫ η, logWindowHigh d χ h ((2:ℝ)^j) (pow_pos (by norm_num) j) η
      ∂countingLawOfSimple d P) / ((2:ℝ)^j)^d) atTop
      (𝓝 (compactAnchorSquareMass d χ *
        ((∫⁻ u in Set.Ioi (1 : ℝ), positiveTailWeight 0 u * Q d P u).toReal -
          (highLogKernelMass d).toReal))) := by
  apply (highPhysicalExpansion_tendsto d hd P hP hW χ h hχ hh hχsm hunit).congr
  intro j
  rw [integral_congr_ae (logWindowHigh_eq_expansion d (by omega) P hP
    ((log_W_ne_top_iff d P).mp hW) χ h hχ _ (pow_pos (by norm_num) j))]
end SphericalRiesz.Localization
