module

public import Papers.GeneralFunctional.WadFloorFree

/-!
# Weighted average derivative: lower rate for all vanishing radii

The example theorem's four lower rates without the floor on the radii.
Source: `sections/main/examples.tex`, weighted-average-derivative example, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WadFloorFree

open AEParametricRatePreserving ConditionalMeanMultiplier
open WadNormalizedVersionDraft WadNormalizedSelectorDraft WadNormalizedAdmissibilityDraft
  WadNormalizedRateDraft WadC1RateComponents

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1600000 in
-- the statement repeats the four law classes of the example theorem
/-- At the radius of the weighted-average-derivative example theorem and under its conditions
other than the floor constant, if [the anchor's conditional weighted derivative is not almost
everywhere constant](hyp:hNonconst), [the lower rate of the example holds for all vanishing
radius sequences on each of its four law classes](goal): the laws with continuously
differentiable densities, the compatible ones among them, and the two local versions. -/
theorem WadAllRadii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let r := l / 2
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRateAllRadii χ γ α (noShiftLocalModel (c1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRateAllRadii χ γ α (noShiftLocalModel (compatibleC1Laws μX Cd))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false ∧
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  intro r p q γ α χ
  obtain ⟨G,hGM,hG,hAnchorSlice⟩ :=
    WadNormalizedVersionDraft.original_anchor_good_set μX phat l u Cd hb hd
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have h1 : ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat 1 (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ hξ' false :=
    c1_original_all_radii μX Phat phat hp l u Cd 1 one_pos hb hd G hGM hG
      hAnchorSlice ω hω hnondeg ξ hξ hNonconst
  have h2 : ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat 1 (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ hξ' false :=
    compatible_c1_original_all_radii μX Phat phat hp l u Cd 1 one_pos hb hd G hGM hG
      hAnchorSlice ω hω hnondeg ξ hξ hNonconst
  have h3 : ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ hξ' false :=
    c1_original_all_radii μX Phat phat hp l u Cd (l/2) (half_pos hb.1) hb hd G hGM hG
      hAnchorSlice ω hω hnondeg ξ hξ hNonconst
  have h4 : ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ hξ' false :=
    compatible_c1_original_all_radii μX Phat phat hp l u Cd (l/2) (half_pos hb.1) hb hd G
      hGM hG hAnchorSlice ω hω hnondeg ξ hξ hNonconst
  exact ⟨FloorFreeTransport.all_radii_mono_model
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat 1 (l/2) (2*u)))
      (noShiftLocalModel (c1Laws μX Cd))
      (fun PQ hPQ => ⟨local_c1_class_subset μX phat Cd 1 (l/2) (2*u) hPQ.1,hPQ.2⟩)
      χ γ α Phat (trainingMarginal Phat) ξ hξ' false h1,
    FloorFreeTransport.all_radii_mono_model
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat 1 (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      (noShiftLocalModel (compatibleC1Laws μX Cd))
      (fun PQ hPQ => ⟨hPQ.1.2,hPQ.2⟩)
      χ γ α Phat (trainingMarginal Phat) ξ hξ' false h2,h3,h4⟩

end Papers.GeneralFunctional.WadFloorFree
