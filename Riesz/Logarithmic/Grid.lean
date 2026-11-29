import Riesz.Logarithmic.Cube
import Riesz.Stationary.GridScaleGaussian
import Riesz.Geometry.SphericalEnergyBounds

/-! The logarithmic Frullani formula integrated over finite tuples and their cube background. -/

noncomputable section
open MeasureTheory Filter RieszShowcase Riesz.Negative Riesz.Stationary Set
open scoped ENNReal

namespace SphericalRiesz.LogCube

/-- The off-diagonal Frullani density. The diagonal has zero log interaction. -/
def logHeat (r t : ℝ) : ℝ :=
  if r = 0 then 0 else (Real.exp (-t * r ^ 2) - Real.exp (-t)) / t

theorem logHeat_integral (r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (logHeat r) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), logHeat r t) = 2 * (-Real.log r) ∧
      (∫ t in Ioi (0 : ℝ), ‖logHeat r t‖) = 2 * |Real.log r| := by
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    simp [show logHeat 0 = fun _ => 0 by funext t; simp [logHeat]]
  have H := Problem1.part5_log_pointwise r h
  rw [show logHeat r = fun t => (Real.exp (-t * r ^ 2) - Real.exp (-t)) / t by
    funext t; simp only [logHeat, if_neg h.ne']]
  refine ⟨H.1, by linarith only [H.2.1], ?_⟩
  refine Eq.trans (integral_congr_ae ?_) H.2.2
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < t from ht)]

/-- Fubini for the renormalized heat kernel only requires integrability of |log r|. -/
theorem logHeat_integral_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (r : α → ℝ) (hr : Measurable r)
    (hr₀ : ∀ᵐ x ∂μ, 0 ≤ r x) (hlog : Integrable (fun x => Real.log (r x)) μ) :
    IntegrableOn (fun t => ∫ x, logHeat (r x) t ∂μ) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), ∫ x, logHeat (r x) t ∂μ) =
        2 * ∫ x, -Real.log (r x) ∂μ := by
  let F := fun z : ℝ × α => logHeat (r z.2) z.1
  have hm : Measurable F := by
    dsimp [F, logHeat]
    exact Measurable.ite ((hr.comp measurable_snd) (measurableSet_singleton 0))
      measurable_const (by fun_prop)
  have hprod : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    exact ⟨hr₀.mono (fun x hx => (logHeat_integral _ hx).1),
      (hlog.abs.const_mul 2).congr (hr₀.mono (fun x hx => (logHeat_integral _ hx).2.2.symm))⟩
  refine ⟨hprod.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, F z ∂(volume.restrict (Ioi (0 : ℝ))).prod μ := (integral_prod F hprod).symm
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), F (t,x)) ∂μ := integral_prod_symm F hprod
    _ = ∫ x, 2 * (-Real.log (r x)) ∂μ :=
      integral_congr_ae (hr₀.mono fun x hx => (logHeat_integral _ hx).2.1)
    _ = _ := integral_const_mul _ _

/-- The cube's Gaussian discrepancy with the exact correction for its own sites. -/
def logTupleProfile (d m : ℕ) (x : Fin (m ^ d) → Rd d) (t : ℝ) : ℝ :=
  (tupleGaussianExpression d m (t, x) - (m : ℝ)^d * (1 - Real.exp (-t))) / t

private theorem logHeat_integral_measure_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (r : α → ℝ) (hr : Measurable r)
    (hr₀ : ∀ᵐ x ∂μ, 0 < r x) (hlog : Integrable (fun x => Real.log (r x)) μ) :
    let f := fun t : ℝ => ((∫ x, Real.exp (-t * r x ^ 2) ∂μ) - μ.real univ * Real.exp (-t)) / t
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), f t) = 2 * ∫ x, -Real.log (r x) ∂μ := by
  have h := logHeat_integral_measure μ r hr (hr₀.mono fun _ hx => hx.le) hlog
  have he : (fun t => ∫ x, logHeat (r x) t ∂μ) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => ((∫ x, Real.exp (-t * r x ^ 2) ∂μ) - μ.real univ * Real.exp (-t)) / t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hi : Integrable (fun x => Real.exp (-t * r x ^ 2)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))
    calc
      _ = ∫ x, (Real.exp (-t * r x ^ 2) - Real.exp (-t)) / t ∂μ :=
        integral_congr_ae (hr₀.mono fun x hx => if_neg hx.ne')
      _ = _ := by rw [integral_div, integral_sub hi (integrable_const _), integral_const, smul_eq_mul]
  exact ⟨h.1.congr he, (integral_congr_ae he.symm).trans h.2⟩

private theorem pairDistance_pos_ae (d : ℕ) (μ ν : Measure (Rd d)) [SFinite μ] [SFinite ν]
    [NullSingletonClass ν] : ∀ᵐ p : Rd d × Rd d ∂μ.prod ν, 0 < ‖p.1-p.2‖ := by
  apply (Measure.ae_prod_iff_ae_ae (isOpen_lt continuous_const
    (continuous_fst.sub continuous_snd).norm).measurableSet).mpr
  refine Eventually.of_forall fun x => ?_
  have hn : ∀ᵐ y ∂ν, y ≠ x := by
    rw [ae_iff]
    simp
  exact hn.mono fun y hy => norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)

private def backgroundProfile (d : ℕ) (μ ν : Measure (Rd d)) (t : ℝ) : ℝ :=
  ((∫ p : Rd d × Rd d, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂μ.prod ν) -
    (μ.prod ν).real univ * Real.exp (-t)) / t

private theorem integrated_background (d : ℕ) (μ ν : Measure (Rd d)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hlog : Integrable (fun p : Rd d × Rd d => logKernel d p.1 p.2) (μ.prod ν)) :
    IntegrableOn (backgroundProfile d μ ν) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), backgroundProfile d μ ν t) =
        2 * ∫ p : Rd d × Rd d, logKernel d p.1 p.2 ∂μ.prod ν := by
  apply logHeat_integral_measure_pos (μ.prod ν) (fun p => ‖p.1-p.2‖)
    ((measurable_fst.sub measurable_snd).norm) (pairDistance_pos_ae d μ ν)
  simpa [logKernel] using hlog.neg

private def atomProfile (d n : ℕ) (x : Fin n → Rd d) (t : ℝ) : ℝ :=
  ∑ ij : Fin n × Fin n, logHeat ‖x ij.1 - x ij.2‖ t

private theorem integrated_atoms (d n : ℕ) (x : Fin n → Rd d) :
    IntegrableOn (atomProfile d n x) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), atomProfile d n x t) =
      2 * ∑ ij : Fin n × Fin n, logKernel d (x ij.1) (x ij.2) := by
  have h (ij : Fin n × Fin n) := logHeat_integral _ (norm_nonneg (x ij.1 - x ij.2))
  refine ⟨integrable_finsetSum _ fun ij _ => (h ij).1, ?_⟩
  simp only [atomProfile, integral_finsetSum _ (fun ij _ => (h ij).1), (h _).2.1,
    Finset.mul_sum, logKernel]

private theorem atomProfile_eq (d n : ℕ) (x : Fin n → Rd d) (hx : Function.Injective x) (t : ℝ) :
    atomProfile d n x t = (tupleGaussianSum d n t x - (n : ℝ)^2 * Real.exp (-t) -
      n * (1 - Real.exp (-t))) / t := by
  classical
  have h (i j : Fin n) : logHeat ‖x i-x j‖ t =
      (Real.exp (-t * ‖x i-x j‖ ^ 2) - Real.exp (-t) -
        (if i=j then 1 - Real.exp (-t) else 0)) / t := by
    by_cases hij : i = j
    · subst j; simp [logHeat]
    · simp [logHeat, norm_eq_zero, sub_eq_zero, hx.eq_iff, hij]
  unfold atomProfile tupleGaussianSum
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp [Fintype.sum_prod_type, Finset.sum_sub_distrib, pow_two, mul_assoc, mul_sub]


private theorem real_mass_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).real univ = μ.real univ * ν.real univ := by
  simp only [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]

/-- Exact logarithmic discrepancy formula on a balanced finite cube, including the
subtraction of the Gaussian self-interactions of the labeled points. -/
theorem integral_logTupleProfile (d m : ℕ) (hd : 2 ≤ d) (_hm : 0 < m)
    (x : Fin (m^d) → Rd d) (hx : Function.Injective x) (hmem : ∀ i, x i ∈ cube d (m:ℝ)) :
    IntegrableOn (logTupleProfile d m x) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), logTupleProfile d m x t) = 2 * energy d m x := by
  let μ := tupleCounting d (m^d) x
  let ν : Measure (Rd d) := volume.restrict (cube d (m:ℝ))
  letI : IsFiniteMeasure μ := tupleCounting_isFiniteMeasure d _ x
  letI : IsFiniteMeasure ν := cube_background_isFiniteMeasure d m
  letI : NullSingletonClass ν := cube_background_nullSingletonClass d m (by omega)
  have hμS : μ (cube d (m:ℝ))ᶜ = 0 :=
    (tupleCounting_compl_eq_zero_iff d _ x _ (measurableSet_cube _ _)).mpr hmem
  have hνS : ν (cube d (m:ℝ))ᶜ = 0 := by simp [ν, Measure.restrict_apply, (measurableSet_cube d (m:ℝ)).compl]
  have hlog (ρ : Measure (Rd d)) [IsFiniteMeasure ρ] (hρ : ρ (cube d (m:ℝ))ᶜ = 0) :=
    logKernel_prod_integrable_of_concentrated d hd ρ ν Measure.restrict_le_self _
      (cube_isBounded _ _) hρ hνS
  have hA := integrated_atoms d (m^d) x
  have hB := integrated_background d μ ν (hlog μ hμS)
  have hC := integrated_background d ν ν (hlog ν hνS)
  have massμ : μ.real univ = (m:ℝ)^d := by
    simp [μ, measureReal_def, tupleCounting_univ]
  have massν : ν.real univ = (m:ℝ)^d := by
    simp only [ν, measureReal_def, cube_background_mass, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow]
  have decomp : logTupleProfile d m x =ᵐ[volume.restrict (Ioi 0)]
      (fun t => atomProfile d (m^d) x t - 2 * backgroundProfile d μ ν t + backgroundProfile d ν ν t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hi : Integrable (fun p : Rd d × Rd d => Real.exp (-t * ‖p.1-p.2‖^2)) (μ.prod ν) :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)))
    simp only [logTupleProfile, atomProfile_eq _ _ _ hx, tupleGaussianExpression, backgroundProfile,
      real_mass_prod, massμ, massν, integral_prod _ hi, μ, integral_tupleCounting, Nat.cast_pow]
    dsimp only [ν]
    ring
  have hi := (hA.1.sub (hB.1.const_mul 2)).add hC.1
  refine ⟨hi.congr decomp.symm, ?_⟩
  have hab : IntegrableOn (fun t => atomProfile d (m^d) x t - 2 * backgroundProfile d μ ν t) (Ioi 0) := hA.1.sub (hB.1.const_mul 2)
  rw [integral_congr_ae decomp, integral_add hab hC.1,
    integral_sub hA.1 (hB.1.const_mul 2), integral_const_mul, hA.2, hB.2, hC.2]
  have hsymm (a b : Rd d) : logKernel d a b = logKernel d b a := by
    simp only [logKernel, norm_sub_rev a b]
  rw [integral_prod _ (hlog μ hμS)]
  simp only [energy, tupleDiscrepancyCross, μ, ν, integral_tupleCounting, Fintype.sum_prod_type]
  have hswap (i : Fin (m^d)) : (fun a => logKernel d a (x i)) = (fun a => logKernel d (x i) a) :=
    funext fun a => hsymm a (x i)
  simp_rw [hswap]
  ring

end SphericalRiesz.LogCube
