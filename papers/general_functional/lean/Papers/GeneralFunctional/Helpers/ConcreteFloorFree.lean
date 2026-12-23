module

public import Papers.GeneralFunctional.Helpers.ConcreteModels
public import Papers.GeneralFunctional.Helpers.FloorFreeGlue

/-!
# Example lower rates for all vanishing radii

`ConcreteLowerRate` states an example's lower rate for radius sequences that stay above
`cmin / √n`.  `ConcreteLowerRateAllRadii` is the same statement for all vanishing radius
sequences.  The lemmas below obtain the second from the first and a root-`n` bound that holds for
all radius sequences (and, for the rate with the squared regression radius, a quadratic bound for
all vanishing radius sequences).
Source: `sections/main/examples.tex`, the sentence on nuisance-preserving directions in each
example theorem.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- For [the target functional](hyp:χ), [the regression and auxiliary nuisance maps](hyp:γ,α),
[the model of law pairs](hyp:model), [the anchor laws](hyp:P,Q), [the confidence
level](hyp:ξ,hξ) and [the flag adding the squared regression radius](hyp:quadratic),
[one positive constant gives, for every pair of vanishing radius sequences, the eventual minimax
lower bound by that constant times the product of the radii plus the optional squared regression
radius plus the inverse square root of the sample size, on the fitted class anchored at the
anchor laws](goal).  No lower floor on the radii is required. -/
def ConcreteLowerRateAllRadii
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
    Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) → ∃ N₀ : ℕ,
    ∀ n ≥ N₀, 0 < n →
      ENNReal.ofReal (C * ((εγ n : ℝ) * (εα n : ℝ)+
        (if quadratic then (εγ n : ℝ) ^ 2 else 0) + (Real.sqrt n)⁻¹)) ≤
      csRiskAt χ ξ hξ n
        (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ n) (εα n))

namespace ConcreteFloorFree

/-- [A vanishing pair of radius sequences above the floor](hyp:hV,hF) is
[in the example radius regime](goal). -/
lemma regime_of_floor (cmin : ℝ) (εγ εα : ℕ → ℝ≥0)
    (hV : Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)))
    (hF : Assumptions.MainMixedBiasToleranceFloor cmin
      (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ))) :
    Assumptions.ExampleRadiusRegime cmin εγ εα := by
  obtain ⟨hc,N₀,hN₀⟩ := hF
  exact ⟨hc,hV.1,hV.2,N₀,fun n hn _ => hN₀ n hn⟩

/-- [The example rate under the floor without the squared radius](hyp:hFloor), with
[a positive floor constant](hyp:hc), and [a root-`n` bound for all radius sequences](hyp:hRoot)
give [the rate for all vanishing radius sequences](goal). -/
lemma all_radii_of_floor_and_root
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (hc : 0 < cmin)
    (hFloor : ConcreteLowerRate χ γ α model P Q ξ cmin hξ false)
    (hRoot : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ hξ
            (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ N) (εα N))) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ false := by
  have h := FloorFreeGlue.floor_free_mixed
    (fun eg ea N hN => Definitions.CsMinimaxRisk χ N hN ξ hξ
      (fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea)) cmin hc
    (by
      obtain ⟨C,hC,hRate⟩ := hFloor
      refine ⟨C,hC,fun εγ εα hV hF => ?_⟩
      obtain ⟨N₀,hN₀⟩ := hRate εγ εα (regime_of_floor cmin εγ εα hV hF)
      refine ⟨N₀,fun N hNN hN => ?_⟩
      have hB := hN₀ N hNN hN
      simpa only [Bool.false_eq_true, if_false, add_zero, csRiskAt, dif_pos hN] using hB)
    hRoot
  obtain ⟨C,hC,hRate⟩ := h
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hV
  refine ⟨N₀,fun n hn hpos => ?_⟩
  have hB := hN₀ n hn hpos
  simpa only [Bool.false_eq_true, if_false, add_zero, csRiskAt, dif_pos hpos] using hB

/-- [The example rate under the floor with the squared regression radius](hyp:hFloor), with
[a positive floor constant](hyp:hc), [a root-`n` bound for all radius sequences](hyp:hRoot) and
[a quadratic bound for all vanishing radius sequences](hyp:hQuad) give
[the rate for all vanishing radius sequences](goal). -/
lemma all_radii_of_floor_root_and_quadratic
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (hc : 0 < cmin)
    (hFloor : ConcreteLowerRate χ γ α model P Q ξ cmin hξ true)
    (hRoot : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ hξ
            (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ N) (εα N)))
    (hQuad : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * (εγ N : ℝ) ^ 2) ≤
          Definitions.CsMinimaxRisk χ N hN ξ hξ
            (fittedUncertaintyClass model γ α (γ P) (α P Q) (εγ N) (εα N))) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ true := by
  have h := FloorFreeGlue.floor_free_general
    (fun eg ea N hN => Definitions.CsMinimaxRisk χ N hN ξ hξ
      (fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea)) cmin hc
    (by
      obtain ⟨C,hC,hRate⟩ := hFloor
      refine ⟨C,hC,fun εγ εα hV hF => ?_⟩
      obtain ⟨N₀,hN₀⟩ := hRate εγ εα (regime_of_floor cmin εγ εα hV hF)
      refine ⟨N₀,fun N hNN hN => ?_⟩
      have hB := hN₀ N hNN hN
      simpa only [if_true, csRiskAt, dif_pos hN] using hB)
    hRoot hQuad
  obtain ⟨C,hC,hRate⟩ := h
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := hRate εγ εα hV
  refine ⟨N₀,fun n hn hpos => ?_⟩
  have hB := hN₀ n hn hpos
  simpa only [if_true, csRiskAt, dif_pos hpos] using hB

/-- [Two targets that agree on the model](hyp:hEq) have
[the same rate for all vanishing radii](goal), given [the rate for one of them](hyp:hRate). -/
lemma all_radii_congr_target
    (χ ψ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (hEq : ∀ n (hn : 0 < n) (C : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z)),
      C ⊆ model → Definitions.CsMinimaxRisk χ n hn ξ hξ C = Definitions.CsMinimaxRisk ψ n hn ξ hξ C)
    (hRate : ConcreteLowerRateAllRadii ψ γ α model P Q ξ hξ quadratic) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ quadratic := by
  obtain ⟨C,hC,h⟩ := hRate
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := h εγ εα hV
  refine ⟨N₀,fun n hn hpos => ?_⟩
  have hB := hN₀ n hn hpos
  simp only [csRiskAt, dif_pos hpos] at hB ⊢
  rw [hEq n hpos _ (fun PQ hPQ => hPQ.1)]
  exact hB

end ConcreteFloorFree

end Papers.GeneralFunctional
