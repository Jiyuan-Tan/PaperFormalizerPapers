module

public import Papers.GeneralFunctional.AteCovariateTilt

/-!
# Average treatment effect with an unknown covariate density: the `n^{-1/2}` bound

The `n^{-1/2}` bound from two covariate laws that share the fitted nuisances.
Source: `sections/main/main_result.tex`, Theorem `thm:ate-only`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AteUnknownCovariate

set_option maxHeartbeats 1600000 in
-- two covariate laws with densities `1 ± t ψ`, `ψ` the centred fitted contrast
/-- For [measurable fits bounded away from zero and one](hyp:hm,hg,hmargin) whose
[contrast between the two arm regressions is not Lebesgue-almost everywhere
constant](hyp:hNon), and [a confidence level above one half](hyp:hξ), [one positive constant
bounds the risk over the overlap subclass from below by that constant over the square root of
the sample size, for all radii and all sample sizes](goal). -/
theorem root_bound (K : ℕ) (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d)) (c : ℝ)
    (hmargin : Assumptions.EstimatorMargin mhat ghat c) (ξ : ℝ)
    (hξ : Assumptions.AteOnlyQuantile ξ)
    (hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, ghat true x - ghat false x = a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (εm εg : ℝ≥0) (n : ℕ), 0 < n →
      ENNReal.ofReal (C / Real.sqrt n) ≤
        tripleRisk K n ξ (overlapTripleClass K mhat ghat εm εg) := by
  have : IsProbabilityMeasure (ateCubeReference K) := AteCubeComponents.reference_probability K
  have hbase : IsAteNuisancePair mhat ghat :=
    ⟨hm, hg,
      fun x => ⟨by linarith [hmargin.1, (hmargin.2.2.1 x).1],
        by linarith [hmargin.1, (hmargin.2.2.1 x).2]⟩,
      fun d x => ⟨by linarith [hmargin.1, (hmargin.2.2.2 d x).1],
        by linarith [hmargin.1, (hmargin.2.2.2 d x).2]⟩⟩
  -- the fitted contrast, its mean and its centred version
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : AteCube K → ℝ, ∀ x, Δ x = ghat true x - ghat false x :=
    ⟨_, fun _ => rfl⟩
  have hΔm : Measurable Δ := by
    have e : Δ = fun x => ghat true x - ghat false x := funext hΔdef
    rw [e]
    exact (hg true).sub (hg false)
  have hΔB : ∀ x, |Δ x| ≤ 1 := fun x => by
    rw [hΔdef x, abs_le]
    constructor <;>
      linarith [(hbase.2.2.2 true x).1, (hbase.2.2.2 true x).2, (hbase.2.2.2 false x).1,
        (hbase.2.2.2 false x).2]
  have hΔI : Integrable (fun x => Δ x) (ateCubeReference K) :=
    integrable_of_bounded K Δ hΔm 1 hΔB
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∫ x, Δ x ∂ateCubeReference K := ⟨_, rfl⟩
  have hMB : |M| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := ateCubeReference K) (f := Δ) (C := 1)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hΔB x)
    rw [hM, ← Real.norm_eq_abs]
    refine h.trans ?_
    simp
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : AteCube K → ℝ, ∀ x, ψ x = Δ x - M := ⟨_, fun _ => rfl⟩
  have hψm : Measurable ψ := by
    have e : ψ = fun x => Δ x - M := funext hψdef
    rw [e]
    exact hΔm.sub measurable_const
  have hψB : ∀ x, |ψ x| ≤ 2 := fun x => by
    have h1 := abs_le.mp (hΔB x)
    have h2 := abs_le.mp hMB
    rw [hψdef x, abs_le]
    constructor <;> linarith
  have hψ0 : ∫ x, ψ x ∂ateCubeReference K = 0 := by
    have h := integral_sub hΔI (integrable_const M)
    rw [integral_const] at h
    have e : ∫ x, ψ x ∂ateCubeReference K = ∫ x, Δ x - M ∂ateCubeReference K :=
      integral_congr_ae (ae_of_all _ hψdef)
    rw [e, h]
    simp [hM]
  have hψI : Integrable (fun x => ψ x) (ateCubeReference K) :=
    integrable_of_bounded K ψ hψm 2 hψB
  have hsqI : Integrable (fun x => ψ x * ψ x) (ateCubeReference K) :=
    integrable_of_bounded K (fun x => ψ x * ψ x) (hψm.mul hψm) 4 (fun x => by
      rw [abs_mul]
      nlinarith [hψB x, abs_nonneg (ψ x)])
  have hVeq : ∫ x, ψ x * Δ x ∂ateCubeReference K = ∫ x, ψ x * ψ x ∂ateCubeReference K := by
    have h1 : ∫ x, ψ x * Δ x ∂ateCubeReference K =
        ∫ x, ψ x * ψ x + M * ψ x ∂ateCubeReference K :=
      integral_congr_ae (ae_of_all _ fun x => by
        change ψ x * Δ x = ψ x * ψ x + M * ψ x
        rw [show Δ x = ψ x + M by linarith [hψdef x]]
        ring)
    have h2 := integral_add hsqI (hψI.const_mul M)
    rw [integral_const_mul, hψ0, mul_zero, add_zero] at h2
    exact h1.trans h2
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = ∫ x, ψ x * Δ x ∂ateCubeReference K := ⟨_, rfl⟩
  have hVpos : 0 < V := by
    rw [hVdef, hVeq]
    by_contra hle
    have h0 : ∫ x, ψ x * ψ x ∂ateCubeReference K = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun x => mul_self_nonneg (ψ x))
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (ψ x)) hsqI).mp h0
    apply hNon
    refine ⟨M, hae.mono fun x hx => ?_⟩
    have hx0 : ψ x = 0 := mul_self_eq_zero.mp hx
    rw [← hΔdef x]
    linarith [hψdef x]
  have hT : ∀ PX : ProbabilityMeasure (AteCube K),
      Definitions.AteAlternativeTarget PX ghat = ∫ x, Δ x ∂(PX : Measure (AteCube K)) := by
    intro PX
    unfold Definitions.AteAlternativeTarget
    exact integral_congr_ae (ae_of_all _ fun x => (hΔdef x).symm)
  -- the Hellinger budget
  obtain ⟨V2, hV2def⟩ : ∃ V2 : ℝ, V2 = ∫ o, (ψ o.1.1 * ateBinaryDensity mhat ghat o) ^ 2
      ∂(((ateCubeReference K).prod (Measure.count : Measure Bool)).prod
        (Measure.count : Measure Bool)) := ⟨_, rfl⟩
  have hV2 : 0 ≤ V2 := by
    rw [hV2def]
    exact integral_nonneg fun o => sq_nonneg _
  obtain ⟨Cst, hCstdef⟩ : ∃ Cst : ℝ, Cst = 4 / c ^ 2 * V2 := ⟨_, rfl⟩
  have hCst : 0 ≤ Cst := by
    rw [hCstdef]
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg c)) hV2
  have hslack : 1 - ξ < (1 - Real.sqrt (((2 * ξ - 1) ^ 2 / 4) *
      (1 - ((2 * ξ - 1) ^ 2 / 4) / 4))) / 2 := testing_quantile_slack_strict ξ hξ
  have hgap : 0 < 2 * ξ - 1 := by linarith [hξ.1]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (2 * ξ - 1) ^ 2 / 4 := ⟨_, rfl⟩
  rw [← hδdef] at hslack
  have hδ0 : 0 < δ := by
    rw [hδdef]
    positivity
  have hδ2 : δ < 2 := by
    rw [hδdef]
    nlinarith [hξ.1, hξ.2]
  obtain ⟨a, ha0, hacap, -, hbud⟩ :=
    ParametricPathComponents.positive_confidence_amplitude Cst δ (1 / 4) hCst hδ0 (by norm_num)
  refine ⟨a * V, mul_pos ha0 hVpos, fun εm εg n hn => ?_⟩
  obtain ⟨ht0, htcap, htbud⟩ :=
    ParametricPathComponents.rootn_confidence_budget n hn Cst a δ (1 / 4) ha0 hacap hbud
  obtain ⟨t0, ht0def⟩ : ∃ t0 : ℝ, t0 = a / Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  rw [← ht0def] at ht0 htcap htbud
  have htabs : |t0| ≤ 1 / 4 := by
    rw [abs_of_pos ht0]
    exact htcap
  have htabs' : |-t0| ≤ 1 / 4 := by
    rw [abs_neg]
    exact htabs
  obtain ⟨PA, hA⟩ := exists_tilt K ψ hψm hψB hψ0 (-t0) htabs'
  obtain ⟨PB, hB⟩ := exists_tilt K ψ hψm hψB hψ0 t0 htabs
  have hB' : (PB : Measure (AteCube K)) =
      (ateCubeReference K).withDensity (fun x => ENNReal.ofReal (1 - -t0 * ψ x)) := by
    rw [hB]
    congr 1
    funext x
    congr 1
    ring
  let fam : Bool → overlapTripleClass K mhat ghat εm εg := fun b =>
    match b with
    | false => ⟨(PA, ⟨(mhat, ghat), hbase⟩), tilt_box K PA ψ hψm hψB (-t0) htabs' hA,
        base_mem_overlap K PA mhat ghat c hmargin hbase εm εg⟩
    | true => ⟨(PB, ⟨(mhat, ghat), hbase⟩), tilt_box K PB ψ hψm hψB t0 htabs hB,
        base_mem_overlap K PB mhat ghat c hmargin hbase εm εg⟩
  have hTA := tilt_integral K PA ψ hψm hψB (-t0) htabs' hA Δ hΔm hΔB
  have hTB := tilt_integral K PB ψ hψm hψB t0 htabs hB Δ hΔm hΔB
  rw [← hVdef] at hTA hTB
  have hsep : Definitions.AteAlternativeTarget (fam false).val.1 (fam false).val.2.val.2 +
      2 * (t0 * V) ≤
      Definitions.AteAlternativeTarget (fam true).val.1 (fam true).val.2.val.2 := by
    change Definitions.AteAlternativeTarget PA ghat + 2 * (t0 * V) ≤
      Definitions.AteAlternativeTarget PB ghat
    rw [hT PA, hT PB, hTA, hTB]
    exact le_of_eq (by ring)
  have hH0 := tilt_hellinger K n mhat ghat c hmargin hbase ψ hψm hψB (-t0) htabs' PA PB hA hB'
  rw [← hV2def] at hH0
  have hH : Causalean.Stat.Minimax.hellingerSqMeasure
      (Measure.pi (fun _ : Fin n =>
        (ateBinaryLaw (fam false).val.1 (fam false).val.2.val.1 (fam false).val.2.val.2
          (fam false).val.2.property : Measure ((AteCube K × Bool) × Bool))))
      (Measure.pi (fun _ : Fin n =>
        (ateBinaryLaw (fam true).val.1 (fam true).val.2.val.1 (fam true).val.2.val.2
          (fam true).val.2.property : Measure ((AteCube K × Bool) × Bool)))) ≤ δ := by
    refine hH0.trans (le_of_eq_of_le ?_ htbud)
    rw [hCstdef]
    ring
  have hrisk := risk_ge_of_two_points K n ξ (t0 * V) δ hξ
    (overlapTripleClass K mhat ghat εm εg) fam hsep hH hδ2 hslack
  have hval : a * V / Real.sqrt (n : ℝ) = t0 * V := by
    rw [ht0def]
    ring
  rw [hval]
  exact hrisk

end Papers.GeneralFunctional.AteUnknownCovariate
