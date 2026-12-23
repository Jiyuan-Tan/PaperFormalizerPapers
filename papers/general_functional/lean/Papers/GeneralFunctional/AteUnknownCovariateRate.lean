module

public import Papers.GeneralFunctional.AteUnknownCovariateRoot
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-!
# Average treatment effect with an unknown covariate density: the lower rate

The Section 3 theorem: the rate `ε_m ε_g + n^{-1/2}` over the class of triples, already over its
overlap subclass.
Source: `sections/main/main_result.tex`, Theorem `thm:ate-only`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.AteUnknownCovariate
open Papers.GeneralFunctional.OverlapLowerClassRepair

/-- For [a positive cube dimension](hyp:hK), [measurable fits bounded away from zero and
one](hyp:hm,hg,hbounded) whose [contrast between the two arm regressions is not
Lebesgue-almost everywhere constant on the cube](hyp:hNon), and [a confidence level above one
half](hyp:hξ), [one positive constant gives, for all vanishing radius sequences and all large
sample sizes, the lower bound by that constant times the product of the radii plus the inverse
square root of the sample size, for the minimax risk over the triples (covariate density between
one half and two, propensity, arm regressions) within the radii of the fits, and already over the
triples among them whose propensity has overlap](goal). -/
-- @node: thm:ate-only
theorem AteUnknownCovariateRate (K : ℕ) (hK : 0 < K)
    (mhat : AteCube K → ℝ) (ghat : Bool → AteCube K → ℝ)
    (hm : Measurable mhat) (hg : ∀ d, Measurable (ghat d)) (ξ : ℝ)
    (hbounded : Assumptions.EstimatorBounded mhat ghat) (hξ : Assumptions.AteOnlyQuantile ξ)
    (hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, ghat true x - ghat false x = a) :
    ∃ C : ℝ, 0 < C ∧ ∀ εm εg : ℕ → ℝ≥0,
      Assumptions.AteRadiiVanish εm εg → ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) + 1 / Real.sqrt n)) ≤
            tripleRisk K n ξ (overlapTripleClass K mhat ghat (εm n) (εg n)) ∧
          ENNReal.ofReal (C * ((εm n : ℝ) * (εg n : ℝ) + 1 / Real.sqrt n)) ≤
            tripleRisk K n ξ (tripleClass K mhat ghat (εm n) (εg n)) := by
  obtain ⟨c, hmargin⟩ := hbounded
  obtain ⟨C₂, hC₂, hRoot⟩ := root_bound K mhat ghat hm hg c hmargin ξ hξ hNon
  let PX0 : ProbabilityMeasure (AteCube K) :=
    ⟨ateCubeReference K, AteCubeComponents.reference_probability K⟩
  obtain ⟨C₁, hC₁, hProd⟩ :=
    AteOnlyOverlapMarked K hK PX0 rfl mhat ghat hm hg ξ ⟨c, hmargin⟩ hξ
  refine ⟨min C₁ C₂ / 2, by positivity, fun εm εg hV => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hProd εm εg hV
  refine ⟨n₀, fun n hn hpos => ?_⟩
  have hbox : CovariateDensityBox K PX0 :=
    ⟨fun _ => 1, measurable_const, fun _ => by norm_num, by
      change ateCubeReference K = _
      simp⟩
  have key : ENNReal.ofReal (min C₁ C₂ / 2 * ((εm n : ℝ) * (εg n : ℝ) + 1 / Real.sqrt n)) ≤
      tripleRisk K n ξ (overlapTripleClass K mhat ghat (εm n) (εg n)) := by
    have hA := (hn₀ n hn hpos).trans
      (known_law_risk_le K n hpos PX0 rfl ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩
        (overlapUncertaintyClass PX0 mhat ghat (εm n) (εg n))
        (overlapTripleClass K mhat ghat (εm n) (εg n)) (fun mg hmg => ⟨hbox, hmg.1, hmg.2⟩))
    have hB := hRoot (εm n) (εg n) n hpos
    by_cases htop : tripleRisk K n ξ (overlapTripleClass K mhat ghat (εm n) (εg n)) = ⊤
    · rw [htop]
      exact le_top
    · have hA' := (ENNReal.ofReal_le_iff_le_toReal htop).mp hA
      have hB' := (ENNReal.ofReal_le_iff_le_toReal htop).mp hB
      apply (ENNReal.ofReal_le_iff_le_toReal htop).mpr
      have hx : 0 ≤ (εm n : ℝ) * (εg n : ℝ) := mul_nonneg (εm n).2 (εg n).2
      have hy : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
      have hmin : 0 ≤ min (εg n : ℝ) (1 / Real.sqrt n) := le_min (εg n).2 hy
      have h1 := mul_le_mul_of_nonneg_right (min_le_left C₁ C₂) hx
      have h2 := mul_le_mul_of_nonneg_right (min_le_right C₁ C₂) hy
      have h3 : 0 ≤ C₁ * min (εg n : ℝ) (1 / Real.sqrt n) := mul_nonneg hC₁.le hmin
      have h4 : C₂ / Real.sqrt (n : ℝ) = C₂ * (1 / Real.sqrt n) := by ring
      rw [h4] at hB'
      linarith
  exact ⟨key, key.trans (tripleRisk_mono K n ξ _ _ (overlap_subset K mhat ghat (εm n) (εg n)))⟩

end Papers.GeneralFunctional.AteUnknownCovariate
