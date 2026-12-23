module
public import Papers.GeneralFunctional.PlmConditionalCovarianceComponents

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedExamples

/-- A positive joint density and the fixed uniform covariate marginal imply
overlap of both conditional means; overlap is not an additional premise. -/
lemma plm_overlap_of_density {K : ℕ}
    (PX : ProbabilityMeasure (AteCube K))
    (P : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (p : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) P p)
    (hplm : PlmLawCondition PX P) (l : ℝ) (hl : 0 < l)
    (hb : ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ p o) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ᵐ x ∂(PX : Measure _),
      c ≤ plmG PX P x ∧ plmG PX P x ≤ 1-c ∧
      c ≤ plmQ PX P x ∧ plmQ PX P x ≤ 1-c := by
  let c := min l (1/4)
  refine ⟨c, lt_min hl (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hmass := PlmLawComponents.covariate_mass_one PX P p hp hplm.1
  have hm := PlmLawComponents.actual_plm_means PX P p hp
  have hz := (Measure.ae_ae_of_ae_prod hb).mono fun _ h => Measure.ae_count_iff.mp h
  have hx := (Measure.ae_ae_of_ae_prod hz).mono fun _ h => Measure.ae_count_iff.mp h
  filter_upwards [hmass, hm.1, hm.2, hx] with x hmass hg hq hx
  rw [hg, hq]
  simp only [binaryPropensity, PlmLawComponents.rawOutcomeMean, hmass, div_one]
  dsimp only [binaryCovariateMass, binaryTreatmentMass] at hmass ⊢
  have hcl : c ≤ l := min_le_left _ _
  constructor
  · linarith [hx true false, hx true true]
  constructor
  · linarith [hx false false, hx false true]
  constructor
  · linarith [hx false true, hx true true]
  · linarith [hx false false, hx true false]

/-- The revised PLM expected conditional covariance theorem, on the full
PLM neighborhood, with only the printed positive density assumption. -/
theorem PlmNumeratorOfBounds (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (l u ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hb : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂binaryReference (PX : Measure _),
      l ≤ phat o ∧ phat o ≤ u) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, 0 < N → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt N)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) N ξ
          (plmNeighborhoodClass PX Phat εg εq) := by
  obtain ⟨c, hc⟩ := plm_overlap_of_density PX Phat phat hp hplm l hb.1
    (hb.2.2.mono fun _ h => h.1)
  obtain ⟨r, ε₀, C, _hr, hε₀, hC, N₀, hRate⟩ :=
    PlmVersionComponents.plm_numerator_of_ae_overlap K PX hU Phat phat hp hplm
      c l u ξ hpar hc hb
  refine ⟨ε₀, C, hε₀, hC, N₀, ?_⟩
  intro N hN hpos εg εq hg hq hgcap hqcap
  exact (hRate N hN hpos εg εq hg hq hgcap hqcap).trans
    (PlmConditionalCovarianceComponents.single_sample_risk_mono _ _ _ _ _
      Set.inter_subset_left)

/-- The printed PLM assumption is existence of two positive density bounds.
No chosen overlap constant or ordering premise is required. -/
theorem PlmNumerator (K : ℕ) (PX : ProbabilityMeasure (AteCube K))
    (hU : (PX : Measure _) = ateCubeReference K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference (PX : Measure _)) Phat phat)
    (hplm : PlmLawCondition PX Phat)
    (ξ : ℝ) (hpar : Assumptions.PlmDimensionQuantile K ξ)
    (hbounded : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
      ∀ᵐ o ∂binaryReference (PX : Measure _), l ≤ phat o ∧ phat o ≤ u) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, 0 < N → ∀ εg εq : ℝ≥0,
      0 < εg → 0 < εq → (εg : ℝ) ≤ ε₀ → (εq : ℝ) ≤ ε₀ →
      ENNReal.ofReal (C * ((εg : ℝ) * (εq : ℝ) + (Real.sqrt N)⁻¹)) ≤
        singleSampleQuantileRisk (Definitions.PlmEccTarget PX) N ξ
          (plmNeighborhoodClass PX Phat εg εq) := by
  obtain ⟨l,u,hl,_hu,hb⟩ := hbounded
  have hlu : l ≤ u := by
    have : NeZero (binaryReference (PX : Measure (AteCube K))) := by
      refine ⟨?_⟩
      intro hzero
      have hmass := congrArg
        (fun μ : Measure ((AteCube K × Bool) × Bool) => μ Set.univ) hp.2.2
      simp [hzero] at hmass
    obtain ⟨o,ho⟩ := hb.exists
    exact ho.1.trans ho.2
  exact PlmNumeratorOfBounds K PX hU Phat phat hp hplm l u ξ hpar ⟨hl,hlu,hb⟩

end Papers.GeneralFunctional.RevisedExamples



#print axioms Papers.GeneralFunctional.RevisedExamples.PlmNumerator
