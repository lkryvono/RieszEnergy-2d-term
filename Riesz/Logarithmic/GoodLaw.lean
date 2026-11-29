import Riesz.Logarithmic.RepairedBudget
import Riesz.Logarithmic.Fallback
import Riesz.Negative.ReverseCubeComparison

/-! Integrating the conditional logarithmic rounding estimates over good cube inputs. -/
noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Negative Riesz.Configuration
open SphericalRiesz.Localization
open scoped ENNReal Classical Topology

namespace SphericalRiesz.LogCube

/-- For a fixed size the zero-diagonal logarithmic energy has a uniform lower bound
on the actual simple tuples supported in the cube. -/
theorem measureEnergy_uniform_floor (d m : ℕ) (hd : 2 ≤ d) :
    ∃ L : ℝ, ∀ μ : Measure (Rd d), IsSimpleConfiguration d μ →
      μ (cube d (m : ℝ))ᶜ = 0 → μ Set.univ = (m ^ d : ℕ) → L ≤ measureEnergy d m μ := by
  let ν : Measure (Rd d) := volume.restrict (cube d (m:ℝ))
  letI := cube_background_isFiniteMeasure d m
  let K := ∫ z : Rd d, inverseBall z
  have hK : 0 ≤ K := integral_nonneg fun _ => inverseBall_nonneg _
  have hi := integrable_inverseBall (μ := (volume : Measure (Rd d)))
    (by simpa only [Rd, finrank_euclideanSpace_fin] using hd)
  have hs (x : Rd d) : (∫ y, logKernel d x y ∂ν) ≤ K := by
    by_cases h : Integrable (logKernel d x) ν
    · have hf := hi.comp_sub_right x
      calc
        _ ≤ ∫ y, inverseBall (y-x) ∂ν :=
          integral_mono h (hf.mono_measure Measure.restrict_le_self) fun y => by
            rw [logKernel, norm_sub_rev x y]
            exact (le_max_left _ (0 : ℝ)).trans (by simpa using log_posPart_bound (1 : ℝ) zero_lt_one le_rfl (y-x))
        _ ≤ ∫ y : Rd d, inverseBall (y-x) :=
          setIntegral_le_integral hf (ae_of_all _ fun y => inverseBall_nonneg _)
        _ = K := integral_sub_right_eq_self _ x
    · simpa only [integral_undef h] using hK
  obtain ⟨r, hr⟩ := Metric.isBounded_iff.mp (cube_isBounded d (m:ℝ))
  let n := m ^ d
  let D := ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂ν.prod ν
  refine ⟨(∑ _ij : Fin n × Fin n, -max 0 r) - 2 * (n:ℝ) * K + D, ?_⟩
  intro μ hμ hC hm
  obtain ⟨x,hx,rfl⟩ := simple_fixed_count_representation d n μ hμ hm
  have hxin := (tupleCounting_compl_eq_zero_iff d n x _ (measurableSet_cube d (m:ℝ))).mp hC
  rw [measureEnergy_tuple d m hd x hxin]
  have hp (i j : Fin n) : -max 0 r ≤ logKernel d (x i) (x j) := by
    have hb := hr (hxin i) (hxin j)
    rw [dist_eq_norm] at hb
    calc
      -max 0 r ≤ -‖x i - x j‖ := neg_le_neg (hb.trans (le_max_right _ _))
      _ ≤ _ := neg_le_neg (Real.log_le_self (norm_nonneg _))
  have hA := Finset.sum_le_sum (s := Finset.univ) (fun (ij : Fin n × Fin n) _ => hp ij.1 ij.2)
  have hB := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => hs (x i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
  have hsym (i : Fin n) : (fun a => logKernel d a (x i)) = fun a => logKernel d (x i) a :=
    funext fun a => congrArg Neg.neg (congrArg Real.log (norm_sub_rev a (x i)))
  change _ ≤ tupleDiscrepancyCross d n n ν ν (logKernel d) (x,x)
  rw [tupleDiscrepancyCross, iterated_integral_tupleCounting]
  simp only [Riesz.Negative.integral_tupleCounting, hsym]
  dsimp only [D] at *
  linarith only [hA,hB]


/-- A common lower bound and an integrable upper bound on the conditional means
give absolute integrability on the product probability space. -/
theorem integrable_prod_of_conditional_upper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsFiniteMeasure P] (Q : Measure β) [IsProbabilityMeasure Q]
    (f : α × β → ℝ) (hf : StronglyMeasurable f) (U : α → ℝ) (hU : Integrable U P) (L : ℝ)
    (hfloor : ∀ᵐ z ∂P.prod Q, L ≤ f z)
    (hsection : ∀ᵐ x ∂P, Integrable (fun y => f (x,y)) Q ∧ (∫ y, f (x,y) ∂Q) ≤ U x) :
    Integrable f (P.prod Q) := by
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  refine ⟨hsection.mono fun _ h => h.1, ?_⟩
  have hUpper : Integrable (fun x => U x + 2*|L|) P := hU.add (integrable_const _)
  apply hUpper.mono' hf.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [hsection, Measure.ae_ae_of_ae_prod hfloor] with x h hx
  have hab : ∀ᵐ y ∂Q, ‖f (x,y)‖ ≤ f (x,y) + 2 * |L| := hx.mono fun y hy => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [neg_abs_le L], by linarith [abs_nonneg L]⟩
  have hb := integral_mono_ae h.1.norm (h.1.add (integrable_const (2 * |L|))) hab
  simp only [Pi.add_apply] at hb
  rw [integral_add h.1 (integrable_const (2 * |L|)), integral_const, probReal_univ, one_smul] at hb
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hb.trans (add_le_add h.2 le_rfl)


/-- Integrating the per-input estimate does not assume integrability of the
rounded law. The fixed-count lower bound supplies the missing Fubini hypothesis. -/
theorem cubeGoodRoundedLaw_integrate (d m k : ℕ) (hd : 2 ≤ d)
    (R : ℝ) (hR : 1 ≤ R) (hsize : (m : ℝ) = (2 : ℝ)^k * R)
    (χ h : Rd d → ℝ) (δ H : ℝ) (hi : CubeRepairInputHypotheses d m χ h δ H)
    (P : ConfigurationLaw d) (hP : Admissible d P)
    (hD2 : Integrable (fun μ => (cubeCutoffDiscrepancy d m χ μ)^2) P)
    (J : Measure (Rd d) → ℝ) (hJ : IntegrableOn J (cubeRepairGoodEvent d m χ δ H) P)
    (c : ℝ) (hc : 0 ≤ c)
    (hper : ∀ᵐ μ ∂P.restrict (cubeRepairGoodEvent d m χ δ H),
      let F := countStratumRoundedOutput d m k R χ h
      let Z := randomRepairedInputMarks (halfUnitDiffuseCount d m)
      Integrable (fun z => measureEnergy d m (F (μ,z))) Z ∧
      (∫ z, measureEnergy d m (F (μ,z)) ∂Z) ≤ J μ +
        c * (R * ((m:ℝ)^d - cubeCutoffMass d m (fun x => (χ x)^2) μ) +
          (m:ℝ)^d * R^(1-(d:ℝ)))) :
    let G := cubeRepairGoodEvent d m χ δ H
    let A := cubeGoodRoundedLaw d m k R χ h δ H P
    let V := (m:ℝ)^d
    let M := ∫ μ, (cubeCutoffDiscrepancy d m χ μ)^2 ∂P
    let T := δ*V/(2*H)
    Integrable (measureEnergy d m) A ∧
      (∫ η, measureEnergy d m η ∂A) ≤ (∫ μ in G, J μ ∂P) +
        c * (R * (V - (∫ x in cube d (m:ℝ), (χ x)^2) + M/T) + V * R^(1-(d:ℝ))) := by
  letI := hP.1
  let G := cubeRepairGoodEvent d m χ δ H
  let A := cubeGoodRoundedLaw d m k R χ h δ H P
  let F := countStratumRoundedOutput d m k R χ h
  let Z := randomRepairedInputMarks (halfUnitDiffuseCount d m)
  let V := (m:ℝ)^d
  let M := ∫ μ, (cubeCutoffDiscrepancy d m χ μ)^2 ∂P
  let T := δ*V/(2*H)
  let B := fun μ => V - cubeCutoffMass d m (fun x => (χ x)^2) μ
  let U := fun μ => J μ + c*(R*B μ+V*R^(1-(d:ℝ)))
  have hRpos := zero_lt_one.trans_le hR
  have hG : MeasurableSet G := measurableSet_cubeRepairGoodEvent d m χ hi.cutoff_measurable δ H
  have hF : Measurable F := measurable_countStratumRoundedOutput d m k R χ h
    hi.cutoff_measurable hi.correction_measurable
  have hmap : MeasurePreserving F ((P.restrict G).prod Z) A := ⟨hF,rfl⟩
  have hf := (measureEnergy_measurable d m).comp_measurable hF
  have hb := cubeGoodRoundingBudget_bound d m χ h δ H hi P hP hD2
  have hBi : Integrable B (P.restrict G) := hb.1.integrableOn
  have hRB : Integrable (fun μ => R*B μ+V*R^(1-(d:ℝ))) (P.restrict G) :=
    (hBi.const_mul R).add (integrable_const _)
  have hU : Integrable U (P.restrict G) := hJ.add (hRB.const_mul c)
  obtain ⟨L, hL⟩ := measureEnergy_uniform_floor d m hd
  have hfloor : ∀ᵐ z ∂(P.restrict G).prod Z, L ≤ measureEnergy d m (F z) :=
    hmap.quasiMeasurePreserving.ae ((cubeGoodRoundedLaw_class d m k hd R hRpos hsize χ h δ H hi P hP).mono
      (fun η hη => hL η hη.1 hη.2.1 hη.2.2))
  have hprod := integrable_prod_of_conditional_upper (P.restrict G) Z
    ((measureEnergy d m) ∘ F) hf U hU L hfloor hper
  have hiA : Integrable (measureEnergy d m) A := (hmap.integrable_comp
    (measureEnergy_measurable d m).aestronglyMeasurable).mp hprod
  refine ⟨hiA, ?_⟩
  have hval : (∫ η, measureEnergy d m η ∂A) =
      ∫ μ in G, ∫ z, measureEnergy d m (F (μ,z)) ∂Z ∂P := by
    rw [← hmap.map_eq, integral_map hF.aemeasurable (measureEnergy_measurable d m).aestronglyMeasurable]
    exact integral_prod _ hprod
  have hav := integral_mono_ae hprod.integral_prod_left hU (hper.mono (fun _ h => h.2))
  have hg : P.real G ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ G)
  have hvr : 0 ≤ V*R^(1-(d:ℝ)) := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hRpos.le _)
  have hbound : R * (∫ μ in G, B μ ∂P) + P.real G * (V*R^(1-(d:ℝ))) ≤
      R * (V - (∫ x in cube d (m:ℝ), (χ x)^2) + M/T) + V*R^(1-(d:ℝ)) :=
    add_le_add (mul_le_mul_of_nonneg_left hb.2 hRpos.le)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg hvr)
  change (∫ η, measureEnergy d m η ∂A) ≤ _
  rw [hval]
  apply hav.trans
  dsimp only [U]
  rw [integral_add hJ (hRB.const_mul c), integral_const_mul, integral_add (hBi.const_mul R) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound hc)


/-- The actual restricted output law has finite expected logarithmic energy.
Any integrable expression agreeing with the pre-rounding energy on good inputs
can be used for the stationary comparison. -/
theorem cubeGoodRoundedLaw_log_bound (d m k : ℕ) (hd : 2 ≤ d)
    (R : ℝ) (hR : 1 ≤ R) (hsize : (m : ℝ) = (2 : ℝ)^k * R)
    (χ h : Rd d → ℝ) (δ H : ℝ) (hi : CubeRepairInputHypotheses d m χ h δ H)
    (P : ConfigurationLaw d) (hP : Admissible d P)
    (hD2 : Integrable (fun μ => (cubeCutoffDiscrepancy d m χ μ)^2) P)
    (J : Measure (Rd d) → ℝ) (hJ : IntegrableOn J (cubeRepairGoodEvent d m χ δ H) P)
    (hmatch : ∀ (μ : Measure (Rd d)), IsSimpleConfiguration d μ →
      μ ∈ cubeRepairGoodEvent d m χ δ H → ∀ (a : ℕ) (x : Fin a → Rd d),
      Function.Injective x → tupleCounting d a x = μ.restrict (cube d (m:ℝ)) →
      let I := cubeLabeledRepairedInput d m a χ h μ x
      let β := volume.restrict (cube d (m:ℝ))
      finiteDiscrepancyCross d (logKernel d) I β I β = J μ) :
    let G := cubeRepairGoodEvent d m χ δ H
    let A := cubeGoodRoundedLaw d m k R χ h δ H P
    let V := (m:ℝ)^d
    let M := ∫ μ, (cubeCutoffDiscrepancy d m χ μ)^2 ∂P
    let T := δ*V/(2*H)
    Integrable (measureEnergy d m) A ∧
      (∫ η, measureEnergy d m η ∂A) ≤ (∫ μ in G, J μ ∂P) +
        (8*(Real.sqrt d*(1/2)) + 2*cubeRoundingConstant d 1) *
          (R * (V - (∫ x in cube d (m:ℝ), (χ x)^2) + M/T) + V * R^(1-(d:ℝ))) := by
  have hc := (cubeRoundingConstant_pos d 1 zero_lt_one (by exact_mod_cast (show 1 < d by omega))).le
  apply cubeGoodRoundedLaw_integrate d m k hd R hR hsize χ h δ H hi P hP hD2 J hJ _ (by positivity)
  have hG := measurableSet_cubeRepairGoodEvent d m χ hi.cutoff_measurable δ H
  filter_upwards [ae_restrict_of_ae hP.2.1, ae_restrict_mem hG] with μ hs hg
  let a := windowInputCount d (cube d (m:ℝ)) μ
  let x := windowLabel d a (μ.restrict (cube d (m:ℝ)))
  have hl := window_selected_bounded_label_spec d μ hs _ (measurableSet_cube d (m:ℝ)) (cube_isBounded d _)
  have hb := repaired_log_budget d m a k hd R hR hsize χ h δ H hi μ hg x hl.1 hl.2.1
  have hBudget := cubeRoundingBudget_eq_volume_sub_squareMass d m a χ h δ H hi μ hg x hl.2.1
  simpa only [hmatch μ hs hg a x hl.1 hl.2.1, hBudget, countStratumRoundedOutput] using hb


end SphericalRiesz.LogCube
