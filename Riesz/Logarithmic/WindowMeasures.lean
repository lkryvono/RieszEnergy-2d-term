import Riesz.Logarithmic.SignedRepresentation
import Riesz.Logarithmic.Neutral
import Riesz.Negative.ReverseCubeComparison

noncomputable section
open MeasureTheory Set Filter RieszShowcase Riesz.Configuration Riesz.Stationary Riesz.Negative
open scoped ENNReal Classical CompactlySupported
namespace SphericalRiesz.Window

def discrepancy (d : ℕ) (φ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) : ℝ :=
  (∫ x, φ x ∂η.val) - ∫ x, φ x

def positiveWindow (d : ℕ) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) :
    FiniteMeasure (Rd d) :=
  cutoffMeasure d η.val φ + Real.toNNReal (-discrepancy d φ η) • cutoffMeasure d volume ψ

def negativeWindow (d : ℕ) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) :
    FiniteMeasure (Rd d) :=
  cutoffMeasure d volume φ + Real.toNNReal (discrepancy d φ η) • cutoffMeasure d volume ψ

private theorem pos_sub_neg (D : ℝ) :
    (D.toNNReal : ℝ) - ((-D).toNNReal : ℝ) = D := by
  simp only [Real.coe_toNNReal']
  by_cases h : 0 ≤ D <;> simp [max_def] <;> split_ifs <;> linarith

theorem window_signed (d : ℕ) (χ h : C_c(Rd d, ℝ)) (L : ℝ) (hL : 0 < L)
    (η : CountingConfiguration d) :
    let φ := angularScaledCompactWindow d χ L hL
    let ψ := (L^d)⁻¹ • angularScaledCompactWindow d h L hL
    ((positiveWindow d φ ψ η : Measure (Rd d)).toSignedMeasure -
      (negativeWindow d φ ψ η : Measure (Rd d)).toSignedMeasure) =
      negativeR1ScaledInput d χ h L hL η := by
  dsimp only
  let φ := angularScaledCompactWindow d χ L hL
  let ψ := (L^d)⁻¹ • angularScaledCompactWindow d h L hL
  let D := discrepancy d φ η
  let T := (cutoffMeasure d volume ψ : Measure (Rd d)).toSignedMeasure
  change _ = (cutoffMeasure d η.val φ : Measure (Rd d)).toSignedMeasure -
    (cutoffMeasure d volume φ : Measure (Rd d)).toSignedMeasure - D • T
  simp only [positiveWindow, negativeWindow, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
    Measure.toSignedMeasure_add, Measure.toSignedMeasure_smul]
  have hc : ((-D).toNNReal : ℝ) • T - (D.toNNReal : ℝ) • T = - (D • T) := by
    ext S hS
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
    linear_combination -(T S) * pos_sub_neg D
  change _ + ((-D).toNNReal : ℝ) • T - (_ + (D.toNNReal : ℝ) • T) = _
  rw [show ∀ a b : SignedMeasure (Rd d), a + ((-D).toNNReal : ℝ) • T -
      (b + (D.toNNReal : ℝ) • T) = a - b + (((-D).toNNReal : ℝ) • T - (D.toNNReal : ℝ) • T) by
    intro a b; abel, hc]
  abel

private theorem cutoff_mass (d : ℕ) (μ : Measure (Rd d)) [IsFiniteMeasureOnCompacts μ]
    (φ : C_c(Rd d, ℝ)) (hp : ∀ x, 0 ≤ φ x) :
    (cutoffMeasure d μ φ : Measure (Rd d)).real univ = ∫ x, φ x ∂μ := by
  simpa only [integral_const, smul_eq_mul, mul_one] using integral_cutoffMeasure d μ φ hp (fun _ => (1:ℝ))

theorem window_masses (d : ℕ) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d)
    (hp : ∀ x, 0 ≤ φ x) (hq : ∀ x, 0 ≤ ψ x) (hn : ∫ x, ψ x = 1) :
    (positiveWindow d φ ψ η : Measure (Rd d)).real univ =
        (negativeWindow d φ ψ η : Measure (Rd d)).real univ ∧
      (negativeWindow d φ ψ η : Measure (Rd d)).real univ =
        (∫ x, φ x) + ((discrepancy d φ η).toNNReal : ℝ) := by
  simp only [positiveWindow, negativeWindow, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _), measureReal_nnreal_smul_apply, cutoff_mass _ _ _ hp,
    cutoff_mass _ _ _ hq, hn, mul_one, and_true]
  have h := pos_sub_neg (discrepancy d φ η)
  unfold discrepancy at *
  linarith



theorem cutoff_le_smul_volume (d : ℕ) (φ : C_c(Rd d, ℝ)) (a : ℝ)
    (hφ : ∀ x, φ x ≤ a) : (cutoffMeasure d volume φ : Measure (Rd d)) ≤
      ENNReal.ofReal a • volume := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hφ x))

theorem negativeWindow_density (d : ℕ) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d)
    (B : ℝ) (hB : 0 ≤ B) (hφ : ∀ x, φ x ≤ 1) (hψ : ∀ x, ψ x ≤ B) :
    (negativeWindow d φ ψ η : Measure (Rd d)) ≤ ENNReal.ofReal (1 + |discrepancy d φ η| * B) • volume := by
  let D := discrepancy d φ η
  have hc := cutoff_le_smul_volume d φ 1 hφ
  have hb := cutoff_le_smul_volume d ψ B hψ
  change (cutoffMeasure d volume φ : Measure (Rd d)) + ENNReal.ofReal D • (cutoffMeasure d volume ψ : Measure (Rd d)) ≤ _
  calc
    _ ≤ ENNReal.ofReal 1 • volume + ENNReal.ofReal D • (ENNReal.ofReal B • volume) :=
      add_le_add hc (fun S => mul_le_mul_right (hb S) _)
    _ ≤ _ := by
      rw [smul_smul, ← add_smul, ENNReal.ofReal_add zero_le_one (mul_nonneg (abs_nonneg _) hB),
        ENNReal.ofReal_mul (abs_nonneg _)]
      exact fun S => mul_le_mul_left (add_le_add_right (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_abs_self D)) _) _) _

theorem atom_measure_eq (d n : ℕ) (η : CountingConfiguration d) (φ : C_c(Rd d, ℝ))
    (S : Set (Rd d)) (hS : MeasurableSet S) (hφS : tsupport φ ⊆ S) (x : Fin n → Rd d)
    (hx : η.val.restrict S = tupleCounting d n x) :
    (cutoffMeasure d η.val φ : Measure (Rd d)) = weightedAtomicMeasure d n x (fun i => φ (x i)) := by
  rw [cutoffMeasure_eq_weightedTupleMeasure d n η.val φ S hS hφS x hx]
  simp only [weightedTupleMeasure, FiniteMeasure.toMeasure_sum, FiniteMeasure.toMeasure_smul,
    weightedAtomicMeasure, diracProba, ENNReal.ofReal]
  rfl

private theorem weighted_diag (d n : ℕ) (x : Fin n → Rd d) (hx : Function.Injective x)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Neutral.diagMass d (weightedAtomicMeasure d n x w) (weightedAtomicMeasure d n x w) = ∑ i, (w i)^2 := by
  classical
  rw [Neutral.diagMass, weightedAtomicMeasure_prod, measureReal_def]
  have hSet : MeasurableSet {p : Rd d × Rd d | ‖p.1 - p.2‖ = 0} :=
    measurableSet_eq_fun (measurable_fst.sub measurable_snd).norm measurable_const
  have hdir (i j : Fin n) : Measure.dirac (x i,x j) {p : Rd d × Rd d | ‖p.1-p.2‖ = 0} =
      if i = j then 1 else 0 := by
    rw [Measure.dirac_apply' _ hSet]
    simp [Set.indicator_apply, sub_eq_zero, hx.eq_iff]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, hdir, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_pos]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal, hw, pow_two]

private theorem diag_zero_right (d : ℕ) (μ ν : Measure (Rd d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass ν] :
    Neutral.diagMass d μ ν = 0 := by
  have h : ∀ᵐ p : Rd d × Rd d ∂μ.prod ν, ‖p.1-p.2‖ ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq (continuous_fst.sub continuous_snd).norm
      continuous_const).measurableSet.compl).mpr
    refine Eventually.of_forall fun x => ?_
    have hn : ∀ᵐ y ∂ν, y ≠ x := by rw [ae_iff]; simp
    exact hn.mono fun y hy => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.symm)
  simpa [Neutral.diagMass, measureReal_def, ae_iff] using congrArg ENNReal.toReal (ae_iff.mp h)

private theorem diag_comm (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Neutral.diagMass d μ ν = Neutral.diagMass d ν μ := by
  let S := {p : Rd d × Rd d | ‖p.1-p.2‖ = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (measurable_fst.sub measurable_snd).norm measurable_const
  have hs : Prod.swap ⁻¹' S = S := by ext p; exact congrArg (fun z : ℝ => z = 0) (norm_sub_rev p.2 p.1) |> Iff.of_eq
  unfold Neutral.diagMass
  change (μ.prod ν).real S = (ν.prod μ).real S
  rw [← Measure.prod_swap, measureReal_def, Measure.map_apply measurable_swap hS, hs]
  rfl

theorem cutoff_volume_null (d : ℕ) (hd : 0 < d) (φ : C_c(Rd d, ℝ)) :
    NullSingletonClass (cutoffMeasure d volume φ : Measure (Rd d)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  change NullSingletonClass (volume.withDensity (fun x => ENNReal.ofReal (φ x)))
  infer_instance

theorem negativeWindow_null (d : ℕ) (hd : 0 < d) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d) :
    NullSingletonClass (negativeWindow d φ ψ η : Measure (Rd d)) := by
  letI := cutoff_volume_null d hd φ
  letI := cutoff_volume_null d hd ψ
  simp only [negativeWindow, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul]
  constructor
  intro x
  simp [Measure.add_apply, Measure.smul_apply, measure_singleton]

private theorem diag_self_add (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass ν] : Neutral.diagMass d (μ+ν) (μ+ν) = Neutral.diagMass d μ μ := by
  have e : Neutral.diagMass d (μ+ν) (μ+ν) = Neutral.diagMass d μ μ + Neutral.diagMass d ν μ +
      (Neutral.diagMass d μ ν + Neutral.diagMass d ν ν) := by
    simp only [Neutral.diagMass, Measure.prod_add, Measure.add_prod,
      measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [e, diag_comm d ν μ, diag_zero_right d μ ν, diag_zero_right d ν ν, add_zero, zero_add, add_zero]

theorem window_diagonal (d : ℕ) (hd : 0 < d) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d)
    (hs : IsSimpleConfiguration d η.val) (hp : ∀ x, 0 ≤ φ x) :
    Neutral.signedDiagMass d (positiveWindow d φ ψ η) (negativeWindow d φ ψ η) =
      ∫ x, (φ x)^2 ∂η.val := by
  let S := tsupport φ
  have hm : MeasurableSet S := φ.hasCompactSupport.measurableSet
  obtain ⟨n,x,hx,hlabels,_⟩ := simple_bounded_restrict_representation d η.val hs S hm φ.hasCompactSupport.isBounded
  letI := negativeWindow_null d hd φ ψ η
  letI := cutoff_volume_null d hd ψ
  letI : NullSingletonClass ((-discrepancy d φ η).toNNReal • (cutoffMeasure d volume ψ : Measure (Rd d))) := ⟨fun x => by simp [Measure.smul_apply]⟩
  rw [Neutral.signedDiagMass, diag_zero_right d _ (negativeWindow d φ ψ η),
    diag_zero_right d (negativeWindow d φ ψ η) (negativeWindow d φ ψ η), mul_zero, sub_zero, add_zero]
  simp only [positiveWindow, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul]
  rw [diag_self_add, atom_measure_eq d n η φ S hm Subset.rfl x hlabels,
    weighted_diag d n x hx _ (fun i => hp _)]
  have hsup : Function.support (fun a => (φ a)^2) ⊆ S :=
    fun a ha => subset_tsupport φ (fun hh => ha (by simp [hh]))
  conv_rhs => rw [← Set.indicator_eq_self.mpr hsup, integral_indicator hm, hlabels, Riesz.Negative.integral_tupleCounting]

theorem positive_diagonal (d : ℕ) (hd : 0 < d) (φ ψ : C_c(Rd d, ℝ)) (η : CountingConfiguration d)
    (hs : IsSimpleConfiguration d η.val) (hp : ∀ x, 0 ≤ φ x) :
    Neutral.diagMass d (positiveWindow d φ ψ η) (positiveWindow d φ ψ η) =
      ∫ x, (φ x)^2 ∂η.val := by
  letI := negativeWindow_null d hd φ ψ η
  simpa only [Neutral.signedDiagMass, diag_zero_right d _ (negativeWindow d φ ψ η),
    mul_zero, sub_zero, add_zero] using window_diagonal d hd φ ψ η hs hp

theorem window_cost_lower (d : ℕ) (hd : 0 < d) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ : C_c(Rd d, ℝ)) (V : ℝ) (η : CountingConfiguration d),
      0 < V → IsSimpleConfiguration d η.val →
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ H/V) →
      (∫ x, φ x) ≤ V → (∫ x, ψ x) = 1 →
      let μ : Measure (Rd d) := positiveWindow d φ ψ η
      let ν : Measure (Rd d) := negativeWindow d φ ψ η
      let k := fun p : Rd d × Rd d => LogCube.logKernel d p.1 p.2
      Integrable k (μ.prod μ) → Integrable k (μ.prod ν) → Integrable k (ν.prod ν) →
      -C * (V + |discrepancy d φ η| + (discrepancy d φ η)^2/V) ≤
        Riesz.Analysis.differenceKernelQuadratic (LogCube.logKernel d) μ ν := by
  obtain ⟨K,hK,h⟩ := Neutral.neutral_log_lower d hd
  refine ⟨K*(2+H), by positivity, ?_⟩
  intro φ ψ V η hV hs hp hq hvol hmass μ ν k haa hab hbb
  let D := discrepancy d φ η
  let B := 1 + |D| * (H/V)
  letI : NullSingletonClass ν := negativeWindow_null d hd φ ψ η
  have hmu := window_masses d φ ψ η (fun x => (hp x).1) (fun x => (hq x).1) hmass
  have hDiag := positive_diagonal d hd φ ψ η hs (fun x => (hp x).1)
  have ha : Neutral.diagMass d μ μ ≤ V + |D| := by
    rw [show Neutral.diagMass d μ μ = _ from hDiag]
    have hsqi : Integrable (fun x => φ x ^ 2) η.val :=
      by simp_rw [pow_two]; exact (φ * φ).integrable (μ := η.val)
    have hle := integral_mono hsqi (φ.integrable (μ := η.val))
      (fun x => by nlinarith only [mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)])
    have hD : (∫ x, φ x ∂η.val) - (∫ x, φ x) = D := rfl
    linarith only [hle, hvol, hD, le_abs_self D]
  have hb : μ.real univ ≤ V + |D| := by
    rw [show μ.real univ = _ from hmu.1.trans hmu.2]
    exact add_le_add hvol (by simp [Real.coe_toNNReal', D, le_abs_self])
  have hc : 0 ≤ B := by dsimp [B]; positivity
  have h' := h μ ν B hc (negativeWindow_density d φ ψ η _ (div_nonneg hH hV.le)
    (fun x => (hp x).2) (fun x => (hq x).2)) hmu.1 haa hab hbb
  apply le_trans _ h'
  rw [neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ ≤ (V+|D|) + (V+|D|)*B := add_le_add ha (mul_le_mul_of_nonneg_right hb hc)
    _ ≤ _ := by
      change _ ≤ (2+H)*(V+|D|+ D^2/V)
      dsimp only [B]
      field_simp [hV.ne']
      nlinarith only [congrArg (fun q : ℝ => H*q) (sq_abs D), sq_nonneg D, mul_nonneg hH (sq_nonneg V), mul_nonneg (abs_nonneg D) hV.le]

end SphericalRiesz.Window
