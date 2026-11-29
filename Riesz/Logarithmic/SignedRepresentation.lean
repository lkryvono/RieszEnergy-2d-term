import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Riesz.Analysis.NegativeGaussian
import Riesz.Logarithmic.Neutral

/-! Invariance of the quadratic energy under a change of positive and negative representatives. -/
noncomputable section

open MeasureTheory Riesz.Analysis RieszShowcase

namespace SphericalRiesz.Neutral

variable {α : Type*} [MeasurableSpace α]

/-- Expressing the signed quadratic in any difference of finite measures gives the
same integral as the Jordan representation. -/
theorem signedQuadratic_of_sub (k : α → α → ℝ) (hsymm : ∀ x y, k x y = k y x)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hk : Integrable (fun z : α × α => k z.1 z.2) ((μ+ν).prod (μ+ν))) :
    signedKernelQuadratic k (μ.toSignedMeasure - ν.toSignedMeasure) =
      differenceKernelQuadratic k μ ν := by
  let p := μ - ν
  let n := ν - μ
  let T := μ+ν
  let F (a b : Measure α) := ∫ z : α × α, k z.1 z.2 ∂a.prod b
  have hm : μ ≤ T := Measure.le_add_right le_rfl
  have hv : ν ≤ T := Measure.le_add_left le_rfl
  have hp : p ≤ T := (Measure.sub_le (μ := μ) (ν := ν)).trans hm
  have hn : n ≤ T := (Measure.sub_le (μ := ν) (ν := μ)).trans hv
  have hbal : μ + n = ν + p := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    have he := Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := μ) (ν := ν)
    change μ.toSignedMeasure - ν.toSignedMeasure = p.toSignedMeasure - n.toSignedMeasure at he
    simpa only [add_comm ν.toSignedMeasure p.toSignedMeasure] using (sub_eq_sub_iff_add_eq_add.mp he)
  have rows (b : Measure α) [IsFiniteMeasure b] (hb : b ≤ T) :
      F μ b - F ν b = F p b - F n b := by
    have hi (a : Measure α) [IsFiniteMeasure a] (ha : a ≤ T) :
        Integrable (fun z : α × α => k z.1 z.2) (a.prod b) := hk.mono_measure (Measure.prod_mono ha hb)
    have hadd := congrArg (fun a => F a b) hbal
    dsimp only [F] at hadd
    rw [Measure.add_prod, Measure.add_prod, integral_add_measure (hi μ hm) (hi n hn),
      integral_add_measure (hi ν hv) (hi p hp)] at hadd
    change _ - _ = _ - _
    linear_combination hadd
  have symmF (a b : Measure α) [IsFiniteMeasure a] [IsFiniteMeasure b] : F a b = F b a :=
    integral_symmetric_kernel k hsymm a b
  rw [signedKernelQuadratic_eq_difference _ hsymm,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  change F p p - 2*F p n + F n n = F μ μ - 2*F μ ν + F ν ν
  linarith only [rows p hp, rows n hn, rows μ hm, rows ν hv,
    symmF p μ, symmF p ν, symmF n μ, symmF n ν, symmF ν μ, symmF n p]


/-- The integrability hypothesis may be checked on the three component products. -/
theorem integrable_symmetric_sum_product (k : α → α → ℝ) (hsymm : ∀ x y, k x y = k y x)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (haa : Integrable (fun z : α × α => k z.1 z.2) (μ.prod μ))
    (hab : Integrable (fun z : α × α => k z.1 z.2) (μ.prod ν))
    (hbb : Integrable (fun z : α × α => k z.1 z.2) (ν.prod ν)) :
    Integrable (fun z : α × α => k z.1 z.2) ((μ+ν).prod (μ+ν)) := by
  have hba : Integrable (fun z : α × α => k z.1 z.2) (ν.prod μ) :=
    hab.swap.congr (Filter.Eventually.of_forall fun z => hsymm z.2 z.1)
  rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
  exact (haa.add_measure hab).add_measure (hba.add_measure hbb)

/-- No integrability side conditions are needed for the Gaussian comparison. -/
theorem signedGaussian_of_sub (d : ℕ) (t : ℝ) (ht : 0 ≤ t) (μ ν : Measure (Rd d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedKernelQuadratic (fun x y : Rd d => Real.exp (-t * ‖x-y‖^2)) (μ.toSignedMeasure - ν.toSignedMeasure) =
    differenceKernelQuadratic (fun x y : Rd d => Real.exp (-t * ‖x-y‖^2)) μ ν :=
  signedQuadratic_of_sub _ (fun x y => by rw [norm_sub_rev x y]) μ ν
    (integrable_gaussian_prod_measure t ht (μ+ν) (μ+ν))

theorem signedLog_of_sub (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (haa : Integrable (fun z : Rd d × Rd d => LogCube.logKernel d z.1 z.2) (μ.prod μ))
    (hab : Integrable (fun z : Rd d × Rd d => LogCube.logKernel d z.1 z.2) (μ.prod ν))
    (hbb : Integrable (fun z : Rd d × Rd d => LogCube.logKernel d z.1 z.2) (ν.prod ν)) :
    signedKernelQuadratic (LogCube.logKernel d) (μ.toSignedMeasure - ν.toSignedMeasure) =
      differenceKernelQuadratic (LogCube.logKernel d) μ ν := by
  have hsymm (x y : Rd d) : LogCube.logKernel d x y = LogCube.logKernel d y x := by
    simp only [LogCube.logKernel, norm_sub_rev x y]
  exact signedQuadratic_of_sub _ hsymm μ ν (integrable_symmetric_sum_product _ hsymm μ ν haa hab hbb)

theorem signedDiagMass_eq_signedQuadratic (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    signedDiagMass d μ ν = signedKernelQuadratic (fun x y : Rd d => if x = y then 1 else 0)
      (μ.toSignedMeasure - ν.toSignedMeasure) := by
  classical
  let D := {p : Rd d × Rd d | ‖p.1-p.2‖ = 0}
  have hm : MeasurableSet D := measurableSet_eq_fun (measurable_fst.sub measurable_snd).norm measurable_const
  have hf : (fun p : Rd d × Rd d => if p.1 = p.2 then (1:ℝ) else 0) = D.indicator (fun _ => (1:ℝ)) := by
    funext p
    simp only [Set.indicator_apply, D, Set.mem_setOf_eq, norm_eq_zero, sub_eq_zero]
  have hi (a b : Measure (Rd d)) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      (∫ p : Rd d × Rd d, (if p.1 = p.2 then (1:ℝ) else 0) ∂a.prod b) = diagMass d a b := by
    rw [hf, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [signedQuadratic_of_sub _ (fun x y => by by_cases h : x=y <;> simp [h, eq_comm]) μ ν
      (by rw [hf]; exact (integrable_const _).indicator hm)]
  simp only [signedDiagMass, differenceKernelQuadratic, hi]

end SphericalRiesz.Neutral
