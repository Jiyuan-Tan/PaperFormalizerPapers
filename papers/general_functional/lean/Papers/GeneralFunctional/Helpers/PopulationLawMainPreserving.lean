module
public import Papers.GeneralFunctional.Helpers.PopulationLawMain
public import Papers.GeneralFunctional.Helpers.PopulationParametricPreserving
public import Papers.GeneralFunctional.Helpers.PopulationCase2QuadraticOnly
public import Papers.GeneralFunctional.Helpers.FloorFreeGlue

/-! The two main lower-rate theorems without a lower floor on the radii, under a
nuisance-preserving parametric direction. Each is obtained from the theorem with the floor, the
floor-free root-`N` rate and (for the non-affine rate) the floor-free quadratic rate. -/
public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.PopulationLawMainPreserving
open RieszExtensionTargetBackend RawCommonVersionsProposal PopulationModelRestriction
open AEParametricRatePreserving

section mixed
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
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
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "pChosen" => AdmissibleDensityChoices.training μ₁ μ₂ μW M
local notation "qChosen" => AdmissibleDensityChoices.target μ₁ μ₂
local notation "model" => FullLawInvariantComponents.lawFeasibleModel μ₁ μ₂ μW M coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (pChosen P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (pChosen P) (qChosen Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

variable (κ : ProbabilityMeasure ((Z₁ × Z₂) × W) → Kernel (Z₁ × Z₂) W)

/-- The non-affine main lower rate for all vanishing radius sequences: under the hypotheses of
`PopulationLawMain.Physical.source_population_general_main_law_forχ` and
[a nuisance-preserving parametric direction](hyp:h_preserving), [the minimax quantile risk on the
population fitted class is eventually at least a constant times the tolerance product plus the
squared regression tolerance plus the inverse square root of the sample size, with no lower floor
on the radii](goal). -/
theorem source_population_general_main_law_preserving_forχ
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw)
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true true)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ)
    (h_preserving : NuisancePreservingParametricDirection μ₁ μ₂ μW pChosen qChosen Phat Qhat
      normG normK valueγ valueα χ model)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨δ,hδ,hFloor⟩ := PopulationLawMain.Physical.source_population_general_main_law_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)
    h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues
  have hRoot := PopulationParametricPreserving.population_parametric_rootn_preserving_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (r := r) (ξ := ξ) (χ := χ)
    h_anchor h_normG h_normK h_convex h_density h_neighborhood.1 h_preserving h_quantile h_owner.1
  let R : ℝ≥0 → ℝ≥0 → (N : ℕ) → 0 < N → ℝ≥0∞ := fun a b N hN =>
    Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
      (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
        (γClass Phat) (αClass Phat Qhat) a b)
  have hSelected (A B) (hAB : (A,B) ∈ model) :
      Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model A B (pChosen A) (qChosen B) := by
    have hAd := Case1FeasibilityComponents.feasibleModel_selected_admissible
      μ₁ μ₂ μW M pChosen qChosen coupling A B
      (by rwa [AdmissibleDensityChoices.selected_model_eq_law_model])
    simpa only [AdmissibleDensityChoices.selected_model_eq_law_model] using hAd
  have hAC (A B) (hAB : (A,B) ∈ model) :
      (trainingMarginal A : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
    have hMarg := GeneralUpperBiasComponents.marginal_represents
      (μ₁.prod μ₂) μW A (pChosen A) (hSelected A B hAB).2.1
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨b₀,b₁,hBounds⟩ := id h_density
  have hRef := BumpReferenceComponents.positive_joint_marginal_reference_ac
    (μ₁.prod μ₂) μW Phat (pChosen Phat) hBounds.1
    (hBounds.2.2.2.2.1.mono fun _ hz => lt_of_lt_of_le hBounds.2.2.1 hz.1)
  have hDirections := sourceMainDirectionsPhysical_to_population μ₁ μ₂ μW model Phat Qhat
    pChosen qChosen normG normK χ γClass αClass γRaw αRaw true true
    h_anchor h_versions hRef hAC h_directions
  have hModel := AdmissibleDensityChoices.selected_model_eq_law_model μ₁ μ₂ μW M coupling
  have hQuad0 := PopulationCase2QuadraticOnly.population_case2_quadratic_only
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := pChosen) (q := qChosen)
    (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (cmin := cmin) (ξ := ξ) (χ := χ)
  rw [hModel] at hQuad0
  have hQuad := hQuad0 (hSelected Phat Qhat h_anchor)
    h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex
    h_representation h_dominated h_neighborhood h_nuisanceC2.1 h_nuisanceBounds
    h_remainder h_change h_targetC2.1 h_hessian hDirections h_owner.1
    h_quantile h_floorConstant
  exact ⟨δ,hδ,FloorFreeGlue.floor_free_general R cmin h_floorConstant hFloor hRoot hQuad⟩

/-- The mixed-bias main lower rate for all vanishing radius sequences: under the hypotheses of
`PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ` and
[a nuisance-preserving parametric direction](hyp:h_preserving), [the minimax quantile risk on the
population fitted class is eventually at least a constant times the tolerance product plus the
inverse square root of the sample size, with no lower floor on the radii](goal). -/
theorem source_population_mixed_main_law_preserving_forχ
    (γRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → Z₁ × Z₂ → ℝ)
    (αRaw : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (h_versions : PhysicalSource.NuisanceVersions (μ₁.prod μ₂) model γClass αClass γRaw αRaw)
    (h_anchor : (Phat,Qhat) ∈ model)
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (pChosen Phat) (qChosen Qhat))
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK r Φ)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (pChosen Phat) (qChosen Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiableWithOperators μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (pChosen Phat) (qChosen Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_directions : SourceMainDirectionsPhysicalWithLaw μ₁ μ₂ μW model Phat Qhat pChosen qChosen
      normG normK χ γRaw αRaw true false)
    (h_owner : PopulationNuisanceVersions.CompatibleOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα pChosen qChosen Phat Qhat)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (hWeak : RieszExtensionCalculusRepair.WeakFixedKernelRieszObjects model κ γRaw αRaw νm νρ m₁ ρ domain)
    (hMom : ∀ PQ ∈ model, ∀ f ∈ domain, Integrable (fun z => m₁ z f) (PQ.2 : Measure _))
    (hValues : EvaluatesExtensionOnAvailableClasses model κ γRaw αRaw νm νρ m₁ ρ domain hWeak hMom χ)
    (hAffine : Assumptions.MixedBiasAffineScore ρ)
    (hKernelMoment : ∀ PQ ∈ model,
      ConditionalFamilySourceDraft.KernelScoreMoment PQ.1 (κ PQ.1) ρ (γRaw PQ.1))
    (hExpected : RieszExtensionSourceBindings.SourceDisplayedMomentConditions
      model κ γRaw αRaw νm m₁ ρ domain (fun _ => (∅ : Set (Z₁ × Z₂ → ℝ))))
    (h_preserving : NuisancePreservingParametricDirection μ₁ μ₂ μW pChosen qChosen Phat Qhat
      normG normK valueγ valueα χ model)
    : ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
              (γClass Phat) (αClass Phat Qhat) (εγ N) (εα N)) := by
  obtain ⟨δ,hδ,hFloor⟩ := PopulationLawMain.Physical.source_population_mixed_main_law_displayed_forχ (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK) (m₁ := m₁) (ρ := ρ) (νm := νm) (νρ := νρ) (domain := domain) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ) (r := r) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃) (cmin := cmin) (ξ := ξ) (χ := χ) (κ := κ) (γRaw := γRaw) (αRaw := αRaw)
    h_versions h_anchor h_normG h_normK h_normModG h_normModK h_density h_nontrivial h_convex h_representation h_dominated h_neighborhood h_nuisanceC2 h_nuisanceBounds h_remainder h_change h_targetC2 h_hessian h_directions h_owner h_quantile h_floorConstant hWeak hMom hValues hAffine hKernelMoment hExpected
  have hRoot := PopulationParametricPreserving.population_parametric_rootn_preserving_law_forχ
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (γClass := γClass) (αClass := αClass) (Γγ := Γγ) (Γα := Γα)
    (valueγ := valueγ) (valueα := valueα) (r := r) (ξ := ξ) (χ := χ)
    h_anchor h_normG h_normK h_convex h_density h_neighborhood.1 h_preserving h_quantile h_owner.1
  let R : ℝ≥0 → ℝ≥0 → (N : ℕ) → 0 < N → ℝ≥0∞ := fun a b N hN =>
    Definitions.CsMinimaxRisk χ N hN ξ ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
      (PopulationAlphaClasses.FittedClass (μ₁.prod μ₂) model γClass αClass Phat
        (γClass Phat) (αClass Phat Qhat) a b)
  exact ⟨δ,hδ,FloorFreeGlue.floor_free_mixed R cmin h_floorConstant hFloor hRoot⟩

end mixed
end Papers.GeneralFunctional.PopulationLawMainPreserving
