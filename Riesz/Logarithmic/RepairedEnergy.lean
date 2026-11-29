import Riesz.Logarithmic.RepairedBudget
import Riesz.Logarithmic.WindowCost
import Riesz.Logarithmic.SignedRepresentation
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Stationary Riesz.Negative Riesz.Configuration
open SphericalRiesz.LogCube SphericalRiesz.Neutral
open scoped ENNReal CompactlySupported

namespace SphericalRiesz.Localization
open private cubeCutoffDiscrepancy_eq_compact from Riesz.Negative.ReverseCubeComparison

/-- On a good input the physical pre-rounding energy is exactly the signed,
neutralized logarithmic window cost of the stationary counting configuration. -/
theorem repaired_input_eq_window_cost (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (χ h : C_c(Rd d, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (δ H : ℝ)
    (hi : CubeRepairInputHypotheses d m (fun x => χ ((m:ℝ)⁻¹ • x))
      (fun x => ((m:ℝ)^d)⁻¹ * h ((m:ℝ)⁻¹ • x)) δ H)
    (hφs : tsupport (fun x : Rd d => χ ((m:ℝ)⁻¹ • x)) ⊆ cube d (m:ℝ))
    (hHs : tsupport (fun x : Rd d => ((m:ℝ)^d)⁻¹ * h ((m:ℝ)⁻¹ • x)) ⊆ cube d (m:ℝ)) :
    let hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    let φ := angularScaledCompactWindow d χ (m:ℝ) hmR
    let Hm := ((m:ℝ)^d)⁻¹ • angularScaledCompactWindow d h (m:ℝ) hmR
    ∀ μ : Measure (Rd d), IsSimpleConfiguration d μ → μ ∈ cubeRepairGoodEvent d m φ δ H →
      ∀ (a : ℕ) (x : Fin a → Rd d), Function.Injective x →
      tupleCounting d a x = μ.restrict (cube d (m:ℝ)) →
      let I := cubeLabeledRepairedInput d m a φ Hm μ x
      let β := volume.restrict (cube d (m:ℝ))
      finiteDiscrepancyCross d (logKernel d) I β I β =
        logWindowCost d χ h (m:ℝ) hmR (countingOfSimple d μ) := by
  dsimp only
  intro μ hμ hg a x _hinj hl
  let hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let φ := angularScaledCompactWindow d χ (m:ℝ) hmR
  let Hm := ((m:ℝ)^d)⁻¹ • angularScaledCompactWindow d h (m:ℝ) hmR
  let I := cubeLabeledRepairedInput d m a φ Hm μ x
  let β : Measure (Rd d) := volume.restrict (cube d (m:ℝ))
  letI : IsFiniteMeasure β := cube_background_isFiniteMeasure d m
  have hη := countingOfSimple_val d μ hμ
  have hsid := cubeLabeledRepairedInput_compact_signed_identity d m a φ Hm δ H hi
    hφs hHs (countingOfSimple d μ) (by simpa only [hη] using hg) x
    (by simpa only [hη] using hl)
  have hphi := angularScaledCompactWindow_nonneg d χ hχ _ hmR
  rw [cubeCutoffDiscrepancy_eq_compact d m φ hphi hφs] at hsid
  have hsid' : (I : Measure (Rd d)).toSignedMeasure - β.toSignedMeasure =
      negativeR1ScaledInput d χ h (m:ℝ) hmR (countingOfSimple d μ) := by
    conv_lhs => unfold I; rw [← hη]
    exact hsid
  obtain ⟨hx,hw,_,_⟩ := cubeRepairedDiffuse_labeled_inputs d m a φ Hm δ H hi μ hg x hl
  have hself := repaired_self_integrable d m a hd φ Hm μ x hx (fun i => (hw i).2)
  have hβ : β (cube d (m:ℝ))ᶜ = 0 := by
    simp [β,Measure.restrict_apply (measurableSet_cube d (m:ℝ)).compl]
  have hI : (I : Measure (Rd d)) (cube d (m:ℝ))ᶜ = 0 := by
    have hbranch := (randomRepairedHalfUnitBranch_cube_input d m a 0 hd (m:ℝ) hmR (by simp)
      φ Hm δ H hi μ hg x _hinj hl)
    obtain ⟨_,_,hwmeasure,_⟩ := cubeRepairedDiffuse_labeled_inputs d m a φ Hm δ H hi μ hg x hl
    have he := hbranch.2 _ (measurableSet_cube d (m:ℝ)).compl
    rw [lintegral_congr_ae (hbranch.1.mono (fun p hp => hp.2)), lintegral_zero, hwmeasure] at he
    exact he.symm
  have hmix := logKernel_prod_integrable_of_concentrated d hd (I : Measure (Rd d)) β Measure.restrict_le_self
    _ (cube_isBounded d _) hI hβ
  have hbb := logKernel_prod_integrable_of_concentrated d hd β β Measure.restrict_le_self
    _ (cube_isBounded d _) hβ hβ
  change finiteDiscrepancyCross d (logKernel d) I β I β =
    Riesz.Analysis.signedKernelQuadratic (logKernel d) _
  rw [← hsid', signedLog_of_sub d _ _ hself hmix hbb, Riesz.Analysis.differenceKernelQuadratic,
    finiteDiscrepancyCross, Riesz.Analysis.integral_symmetric_kernel (logKernel d)
      (fun y z => congrArg (fun r => -Real.log r) (norm_sub_rev y z)) β I]
  ring

end SphericalRiesz.Localization
