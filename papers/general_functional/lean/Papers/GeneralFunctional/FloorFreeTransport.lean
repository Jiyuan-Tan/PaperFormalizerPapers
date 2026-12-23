module

public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree
public import Papers.GeneralFunctional.AttRateTransportComponents
public import Papers.GeneralFunctional.MainRateComponents

/-!
# Transport of example lower rates for all vanishing radii

The lower rate for all vanishing radius sequences passes from a model to a larger model, between
targets that agree on the model, and between nuisance selectors with the same fitted classes.
Source: `sections/main/examples.tex`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FloorFreeTransport

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- [The rate for all vanishing radii on a model](hyp:hRate) gives [the same rate on a larger
model](goal), for [an inclusion of models](hyp:hSub). -/
lemma all_radii_mono_model
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)) (hSub : small ⊆ large)
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (quadratic : Bool)
    (hRate : ConcreteLowerRateAllRadii χ γ α small P Q ξ hξ quadratic) :
    ConcreteLowerRateAllRadii χ γ α large P Q ξ hξ quadratic := by
  obtain ⟨C,hC,hLarge⟩ := hRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hV
  obtain ⟨N,hN⟩ := hLarge εγ εα hV
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hFitSub := AttRateTransportComponents.fitted_class_mono_model small large hSub γ α (γ P)
    (α P Q) (εγ n) (εα n)
  have hRisk := MainRateComponents.cs_minimax_mono_class χ n hpos ξ hξ _ _ hFitSub
  simp only [csRiskAt,dif_pos hpos] at h ⊢
  exact h.trans hRisk

/-- [The rate for all vanishing radii for one target](hyp:hRate) gives [the same rate for a
target that agrees with it on the model](goal), by [the agreement](hyp:hEq). -/
lemma all_radii_congr_on_model
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (quadratic : Bool)
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (hEq : ∀ RS ∈ model, χ RS.1 RS.2 = ψ RS.1 RS.2)
    (hRate : ConcreteLowerRateAllRadii ψ γ α model P Q ξ hξ quadratic) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ quadratic :=
  ConcreteFloorFree.all_radii_congr_target χ ψ γ α model P Q ξ hξ quadratic
    (fun n hn C hsub => AttRateTransportComponents.cs_minimax_congr_on_class χ ψ n hn ξ hξ C
      (fun RS hRS => hEq RS (hsub hRS))) hRate

/-- [The rate for all vanishing radii with one pair of nuisance selectors](hyp:hRate) gives
[the same rate with a second pair](goal) when [the two pairs define the same fitted classes at
every pair of radii](hyp:hEq). -/
lemma all_radii_congr_fitted
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ γ' : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α α' : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (quadratic : Bool)
    (hEq : ∀ eg ea : ℝ≥0, fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea =
      fittedUncertaintyClass model γ' α' (γ' P) (α' P Q) eg ea)
    (hRate : ConcreteLowerRateAllRadii χ γ' α' model P Q ξ hξ quadratic) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ quadratic := by
  obtain ⟨C,hC,h⟩ := hRate
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := h εγ εα hV
  refine ⟨N₀,fun n hn hpos => ?_⟩
  rw [hEq (εγ n) (εα n)]
  exact hN₀ n hn hpos

end Papers.GeneralFunctional.FloorFreeTransport
