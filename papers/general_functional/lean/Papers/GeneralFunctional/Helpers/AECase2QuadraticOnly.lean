module

public import Papers.GeneralFunctional.Helpers.AEGeneralRate

/-!
# Quadratic lower rate for all vanishing radii, in the source presentation

The quadratic part of the source non-affine rate, without a lower floor on the radii.
The proof is the first half of `AEGeneralRate.source_case2_no_order_rate_forχ`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Papers.GeneralFunctional.AECase2QuadraticOnly
open AEGeneralRate
open RieszExtensionTargetBackend

section Port0

open Filter
open scoped NNReal Topology
open RawCommonVersionsProposal Case1RiskComponents
variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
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
  (αClass : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Lp ℝ 2 (μ₁.prod
    μ₂))
  (Γγ : Z₁ → (Z₂ × W → ℝ) → Lp ℝ 2 μ₂)
  (Γα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Lp ℝ 2 μ₂)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (Φ : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → ℝ)
  (d₀ d₁ e₀ e₁ dc : RawDirection (Z₁ × Z₂) W)
  (r ct L₁ L₂ Lχ₂ Lχ₃ b₀ b₁ cmin ξ : ℝ)

variable (p0 : (Z₁ × Z₂) × W → ℝ) (q0 : Z₁ × Z₂ → ℝ)

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))
variable (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)


set_option linter.unusedVariables false in
set_option maxHeartbeats 12000000 in
/-- Under [the statistical anchor and bounded density](hyp:h_anchor,h_density),
[direction norms and modulation controls](hyp:h_normG,h_normK,h_normModG,h_normModK),
[the original local nuisance and target regularity](hyp:h_neighborhood,h_nuisanceC2,h_nuisanceBounds,h_remainder,h_change,h_targetC2,h_hessian),
[nontrivial slicing, convex slices and nuisance slice dependence](hyp:h_nontrivial,h_convex,h_slice),
[the same target's integrable slice identity and dominated derivatives](hyp:h_representation,h_dominated),
[finite directions, law-class invariance and actual rectangles](hyp:h_directions,h_invariant,h_rectangle),
[the nonzero mixed and parametric derivatives](hyp:h_mixed,h_parametric),
[the selected-version owner](hyp:h_owner),
[the quantile, positive floor and modulation feasibility](hyp:h_quantile,h_floorConstant,h_modulation),
and [nonzero diagonal curvature](hyp:hpure),
[prove the original eventual squared-regression-radius plus parametric lower
rate on the same fitted class without an ordering restriction](goal).
Actual common raw presentations and their owner transfers are constructed;
no raw-Riesz membership or supplied rate conclusion is used. -/
lemma source_case2_quadratic_only_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_normModG : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ g : (Z₁ × Z₂) × W
      → ℝ, Integrable g ((μ₁.prod μ₂).prod μW) → normG (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun
      o => ψ o.1.1 * g o)) ≤ ENNReal.ofReal C * normG (((μ₁.prod μ₂).prod μW).withDensityᵥ g))
    (h_normModK : ∀ (ψ : Z₁ → ℝ) (C : ℝ), Measurable ψ → (∀ z, |ψ z| ≤ C) → ∀ k : Z₁ × Z₂ → ℝ,
      Integrable k (μ₁.prod μ₂) → normK ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)) ≤
      ENNReal.ofReal C * normK ((μ₁.prod μ₂).withDensityᵥ k))
    (h_density : Assumptions.AnchorDensityBounds ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p Phat) (q Qhat) b₀ b₁)
    (h_neighborhood : Assumptions.RegularityNeighborhood r ct L₁ L₂ Lχ₂ Lχ₃)
    (h_nuisanceC2 : Assumptions.NuisanceTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat)
      normG normK r valueγ valueα)
    (h_nuisanceBounds : Assumptions.NuisanceDerivativesBounded μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG normK r valueγ valueα L₁ L₂)
    (h_remainder : Assumptions.NuisanceTaylorRemainders μ₁ μ₂ μW M model Phat (p Phat) (q Qhat)
      normG normK r ct valueγ valueα L₂)
    (h_change : Assumptions.FirstDerivativeChanges μ₁ μ₂ μW M model Phat (p Phat) (q Qhat) normG
      normK r ct valueγ valueα L₁)
    (h_targetC2 : Assumptions.TargetTwiceDifferentiable μ₁ μ₂ μW M model (p Phat) (q Qhat) normG
      normK χ r)
    (h_hessian : Assumptions.TargetHessianBounds μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK
      χ r ct Lχ₂ Lχ₃)
    (h_nontrivial : Assumptions.CondSpaceNontrivial μ₁)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_slice : Assumptions.ConditionalSliceDependence μ₁ μ₂ μW M model γClass αClass Γγ Γα
      valueγ valueα)
    (h_representation : TargetSliceIntegralForχ μ₁ μ₂ μW M model χ Φ)
    (h_dominated : Assumptions.SliceDifferentiationUnderIntegral μ₁ μ₂ μW M model (p Phat) (q Qhat) normG normK r Φ)
    (h_directions : Assumptions.MainDirectionsAt μ₁ μ₂ μW model Phat Qhat p q normG normK d₀
      d₁ e₀ e₁ ct)
    (h_invariant : LawInvariantComponents.LawInvariantDirections μ₁ μ₂ μW Phat Qhat γClass αClass d₀ e₀ ct)
    (h_rectangle : LawTwoStepFeasibility μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ ct)
    (h_mixed : Assumptions.MixedCurvatureNonzero μ₁ μ₂ μW Phat Qhat χ d₀ d₁ e₀ e₁)
    (h_parametric : Assumptions.ParametricDirectionAt μ₁ μ₂ μW model Phat Qhat p q normG
      normK χ dc)
    (h_owner : AENuisanceVersions.RawOwner μ₁ μ₂ μW M model γClass αClass Γγ Γα valueγ valueα)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    (h_floorConstant : 0 < cmin)
    (h_modulation : Assumptions.MainMixedBiasModulation μ₁ μ₂ μW model Phat Qhat d₀ d₁ e₀ e₁ dc)

    (hpure : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ e₀)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * (εγ N : ℝ)^2) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  let C := commonMainLawPresentation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  let c := ct/4
  have hct : 0 < ct := h_directions.1
  have hc : 0 < c := by dsimp [c]; positivity
  have hcc : c ≤ ct := by dsimp [c]; linarith
  have hDensityNew := anchorDensityBounds_of_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    Phat Qhat (p Phat) C.p0 (q Qhat) C.q0 b₀ b₁ h_density
    C.anchor_admissible.2.1 C.anchor_admissible.2.2.1 C.p0_ae C.q0_ae
  have hNeighborhoodNew : Assumptions.RegularityNeighborhood r c L₁ L₂ Lχ₂ Lχ₃ :=
    ⟨h_neighborhood.1,hc,h_neighborhood.2.2⟩
  have hC2New := Eq.mpr (nuisanceTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK valueγ valueα) h_nuisanceC2
  have hBoundsNew := Eq.mpr (nuisanceDerivativesBounded_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα L₁ L₂) h_nuisanceBounds
  have hTaylorAnchor := Eq.mpr (nuisanceTaylorRemainders_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₂) h_remainder
  have hTaylorNew := MainRateComponents.nuisance_taylor_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₂ hcc hTaylorAnchor
  have hChangeAnchor := Eq.mpr (firstDerivativeChanges_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Phat valueγ valueα ct L₁) h_change
  have hChangeNew := MainRateComponents.first_change_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct Phat valueγ valueα L₁ hcc hChangeAnchor
  have hTargetNew := Eq.mpr (targetTwiceDifferentiable_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ) h_targetC2
  have hHessianAnchor := Eq.mpr (targetHessianBounds_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK χ ct Lχ₂ Lχ₃) h_hessian
  have hHessianNew := MainRateComponents.target_hessian_shrink_ct μ₁ μ₂ μW M model
    C.p0 C.q0 normG normK r c ct χ Lχ₂ Lχ₃ hcc hHessianAnchor
  have hDominatedNew := Eq.mpr (sliceDifferentiationUnderIntegral_anchor_congr μ₁ μ₂ μW M model
    (p Phat) C.p0 (q Qhat) C.q0 r C.p0_ae C.q0_ae normG normK Φ) h_dominated
  have hDirectionsNew := commonMain_directions μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hInvariantNew := AERawInvariance.commonMain_raw_invariance μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
    γClass αClass Γγ Γα valueγ valueα h_owner h_invariant
  have hRectangleNew := commonMain_rectangles μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle
  have hMixedNew := commonMain_mixed_curvature μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle χ h_mixed
  have hModulationNew := commonMain_modulation μ₁ μ₂ μW M p q coupling Phat Qhat normG normK
    d₀ d₁ e₀ e₁ ct h_convex.1 h_anchor.1 h_directions h_rectangle dc h_modulation
  have hG2 : (C.e 2).1 =ᵐ[((μ₁.prod μ₂).prod μW)] e₀.1 := by
    simpa [mainFourDirections] using (C.e_ae 2).1
  have hK2 : (C.e 2).2 =ᵐ[μ₁.prod μ₂] e₀.2 := by
    simpa [mainFourDirections] using (C.e_ae 2).2
  have hPureNew : Assumptions.NonaffineExtraCurvature μ₁ μ₂ μW Phat Qhat χ (C.e 2) := by
    change targetSecondRaw μ₁ μ₂ μW Phat Qhat χ (C.e 2) (C.e 2) ≠ 0
    rw [targetSecondRaw_congr_ae μ₁ μ₂ μW Phat Qhat χ e₀ e₀ (C.e 2) (C.e 2) hG2 hK2 hG2 hK2]
    exact hpure
  obtain ⟨Cnp,hCnp,hQuadratic⟩ := AECase2Risk.anchor_case2_quadratic_risk_forχ
    (χ := χ)
    (μ₁ := μ₁) (μ₂ := μ₂) (μW := μW) (M := M) (p := p) (q := q) (coupling := coupling)
    (Phat := Phat) (Qhat := Qhat) (normG := normG) (normK := normK)
    (γClass := γClass) (αClass := αClass)
    (Γγ := Γγ) (Γα := Γα) (valueγ := valueγ) (valueα := valueα) (Φ := Φ)
    (d₀ := C.e 0) (d₁ := C.e 1) (e₀ := C.e 2) (e₁ := C.e 3) (dc := dc)
    (r := r) (ct := c) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (b₀ := b₀) (b₁ := b₁) (cmin := cmin) (ξ := ξ) (p0 := C.p0) (q0 := C.q0)
    C.anchor_admissible h_normG h_normK h_normModG h_normModK hDensityNew hNeighborhoodNew
    hC2New hBoundsNew hTaylorNew hChangeNew hTargetNew hHessianNew h_nontrivial h_convex
    h_slice h_representation hDominatedNew hDirectionsNew hInvariantNew
    hRectangleNew hMixedNew h_parametric h_owner h_quantile h_floorConstant hModulationNew hPureNew
  exact ⟨Cnp,hCnp,hQuadratic⟩

end Port0

end Papers.GeneralFunctional.AECase2QuadraticOnly
