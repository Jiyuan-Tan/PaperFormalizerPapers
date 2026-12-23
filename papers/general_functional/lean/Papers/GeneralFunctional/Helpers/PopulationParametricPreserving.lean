module

public import Papers.GeneralFunctional.Helpers.PopulationLawMain
public import Papers.GeneralFunctional.Helpers.AEParametricRate
public import Papers.GeneralFunctional.Helpers.AEParametricRatePreserving
public import Papers.GeneralFunctional.Helpers.PopulationParametric
public import Papers.GeneralFunctional.Helpers.AdmissibleDensityChoices

/-! The parametric lower rate without a floor on the radii, for a nuisance-preserving parametric
direction, on the entire feasible-law model with population nuisance budgets. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.PopulationParametricPreserving
open PopulationParametric AEParametricRatePreserving
open RieszExtensionTargetBackend PopulationModelRestriction



open Filter ProbabilityTheory
open scoped NNReal Topology
open RawCommonVersionsProposal
-- @env: S3
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityTheory.Kernel (Z₁ × Z₂) W)
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (m₁ : (Z₁ × Z₂) → (Z₁ × Z₂ → ℝ) → ℝ)
  (ρ : ((Z₁ × Z₂) × W) → ℝ → ℝ)
  (νm : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (νρ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
  (domain : Set (Z₁ × Z₂ → ℝ))
  (γClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → Lp ℝ 2 (μ₁.prod μ₂))
  (αClass : (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) → ProbabilityMeasure (Z₁ × Z₂) → PopulationL2 P)
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)



variable (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)


set_option linter.unusedVariables false in
/-- Given [the full feasible-law anchor](hyp:h_anchor), [the direction-gauge axioms](hyp:h_normG,h_normK),
[convex integrable slices and bounded anchor density](hyp:h_convex,h_density),
[a positive density-neighbourhood radius](hyp:h_radius),
[one finite locally feasible nuisance-preserving direction with nonzero first target derivative](hyp:h_parametric),
[an interior testing quantile](hyp:h_quantile)
and [the a.e. owner of the selected nuisance classes](hyp:h_owner),
[the population nuisance-class uncertainty sets over all feasible laws have the eventual inverse-square-root
sample-size minimax lower rate for the explicit target χ, for every pair of radius sequences](goal).
No lower floor on the radii is assumed. -/
lemma population_parametric_rootn_preserving_law_forχ
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen
      Phat) (qChosen Qhat))
    (h_radius : 0 < r)
    (h_parametric : NuisancePreservingParametricDirection μ₁ μ₂ μW pChosen qChosen Phat Qhat normG
      normK valueγ valueα χ model)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)

    (h_owner : PopulationNuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨b₀,b₁,hBounds⟩ := h_density
  let η := min r (b₀ / 2)
  have hη : 0 < η := lt_min h_radius (half_pos hBounds.2.2.1)
  have hηr : η ≤ r := min_le_left _ _
  have hηb : η ≤ b₀ / 2 := min_le_right _ _
  have hpLower : ∀ᵐ o ∂(μ₁.prod μ₂).prod μW, b₀ ≤ pChosen Phat o :=
    hBounds.2.2.2.2.1.mono fun _ h => h.1
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ qChosen Qhat z :=
    hBounds.2.2.2.2.2.mono fun _ h => h.1
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hSelected (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model P Q (pChosen P) (qChosen Q) := by
    have hm : (P,Q) ∈ feasibleModel μ₁ μ₂ μW M pChosen qChosen coupling := by
      simpa only [hModel] using hPQ
    simpa only [hModel] using Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling P Q hm
  have hAnchor := hSelected Phat Qhat h_anchor
  have hAC (P : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Q : ProbabilityMeasure (Z₁ × Z₂))
      (hPQ : (P,Q) ∈ model) : (trainingMarginal P : Measure _) ≪ μ₁.prod μ₂ := by
    have hm := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW P (pChosen P)
      (hSelected P Q hPQ).2.1
    rw [← hm.2.2]
    exact withDensity_absolutelyContinuous _ _
  let smallCoupling := fun P Q => coupling P Q ∧
    (P,Q) ∈ LawTube ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) (pChosen Phat) (qChosen Qhat) η
  let small := feasibleModel μ₁ μ₂ μW M pChosen qChosen smallCoupling
  have hEq : small = LocalModel ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      model (pChosen Phat) (qChosen Qhat) η := by
    rw [← hModel]
    ext PQ
    constructor
    · rintro ⟨hp,hq,hF,hC,hTube⟩
      exact ⟨⟨hp,hq,hF,hC⟩,hTube⟩
    · rintro ⟨⟨hp,hq,hF,hC⟩,hTube⟩
      exact ⟨hp,hq,hF,hC,hTube⟩
  have hSub : small ⊆ model := by
    rw [hEq]
    exact localModel_subset _ _ _ _ _ _
  have hAnchorSmall : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M small
      Phat Qhat (pChosen Phat) (qChosen Qhat) := by
    refine ⟨?_,hAnchor.2⟩
    rw [hEq]
    exact localModel_anchor _ _ _ _ _ _ _ _ h_anchor hBounds.1 hBounds.2.1
  obtain ⟨dc,⟨hFinite,hJoint,hNonzero⟩,hPres⟩ := h_parametric
  let family : Fin 1 → RawDirection (Z₁ × Z₂) W := fun _ => dc
  obtain ⟨B,hB,hBudget⟩ := finite_family_direction_budget ((μ₁.prod μ₂).prod μW)
    (μ₁.prod μ₂) normG normK h_normG h_normK family (fun _ => hFinite)
  have hJointSmall : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
      pChosen qChosen small Phat Qhat (((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1)
        ((μ₁.prod μ₂).withDensityᵥ dc.2) := by
    rw [hEq]
    exact jointPerturbation_local ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) model pChosen qChosen
      Phat Qhat (pChosen Phat) (qChosen Qhat) hBounds.1 hBounds.2.1 b₀ B η
      hBounds.2.2.1 hB.le hη hηb hpLower hqLower dc
      hFinite.1 hFinite.2.1 hFinite.2.2.1 hFinite.2.2.2.1
      (hBudget 0).1 (hBudget 0).2.1 hJoint
  have hParamSmall : NuisancePreservingParametricDirection μ₁ μ₂ μW pChosen qChosen Phat Qhat normG
      normK valueγ valueα χ small := ⟨dc,⟨hFinite,hJointSmall,hNonzero⟩,hPres⟩
  obtain ⟨C,hC,hRate⟩ := AEParametricRatePreserving.parametric_rootn_preserving_forχ
    (p := pChosen) (q := qChosen) (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW)
    (M := M) (coupling := smallCoupling) (Phat := Phat) (Qhat := Qhat) (normG := normG)
    (normK := normK) (valueγ := valueγ) (valueα := valueα) (ξ := ξ) (χ := χ)
    hAnchorSmall h_normG h_normK h_convex ⟨b₀,b₁,hBounds⟩ hParamSmall h_quantile
  have hAnchorReverse := (BumpReferenceComponents.anchor_reference_data (μ₁.prod μ₂) μW
    Phat Qhat (pChosen Phat) (qChosen Qhat) b₀ b₁ hBounds).2
  refine ⟨C,hC,?_⟩
  intro εγ εα
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα
  refine ⟨N₀,?_⟩
  intro N hNN hN
  have hVersions := h_owner Phat Qhat (pChosen Phat) (qChosen Qhat) hAnchor
  rw [PopulationAlphaClasses.fittedClass_eq_norm (μ₁.prod μ₂) model γClass αClass Phat
    (γClass Phat) (αClass Phat Qhat) γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)
    hAC hAnchorReverse hVersions.1 hVersions.2.1
    (fun P Q hPQ => (h_owner P Q (pChosen P) (qChosen Q) (hSelected P Q hPQ)).1)
    (fun P Q hPQ => (h_owner P Q (pChosen P) (qChosen Q) (hSelected P Q hPQ)).2.1)]
  exact (hN₀ N hNN hN).trans (MainRateComponents.cs_minimax_mono_class χ N hN ξ
    ⟨lt_trans (by norm_num) h_quantile.1,h_quantile.2⟩ _ _
    (normFittedClass_mono_model small model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) hSub))
end Papers.GeneralFunctional.PopulationParametricPreserving
