module
public import Papers.GeneralFunctional.PlmConditionalCovarianceComponents
public import Papers.GeneralFunctional.FloorFreeTransport

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedExamples

/-- Absolute continuity of the outer covariate marginal follows from that of
the joint law. This transports a reference-a.e. identity to the anchor law. -/
lemma outer_marginal_ac {X V W : Type*}
    [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace W]
    (μX : Measure X) (μV : Measure V) (μW : Measure W)
    [SigmaFinite μX] [SigmaFinite μV] [SigmaFinite μW]
    (P : ProbabilityMeasure ((X × V) × W)) (p : (X × V) × W → ℝ)
    (hp : RepresentsDensity ((μX.prod μV).prod μW) P p) :
    (trainingMarginal (trainingMarginal P) : Measure X) ≪ μX := by
  have h₁ := GeneralUpperBiasComponents.marginal_represents (μX.prod μV) μW P p hp
  have h₂ := GeneralUpperBiasComponents.marginal_represents μX μV
    (trainingMarginal P) (marginalDensity μW p) h₁
  rw [← h₂.2.2]
  exact withDensity_absolutelyContinuous _ _

/-- Laws with the stated regularity and density box, without an additional
essential-supremum neighborhood around the anchor. -/
def boundedDensityLaws {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (regular : (E → ℝ) → Prop) (lo hi : ℝ) : Set (ProbabilityMeasure E) :=
  {P | ∃ p, RepresentsDensity μ P p ∧ regular p ∧ ∀ᵐ o ∂μ, lo ≤ p o ∧ p o ≤ hi}

lemma application_subset_bounded {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (phat : E → ℝ) (r lo hi : ℝ) :
    applicationLawClass μ regular phat r lo hi ⊆ boundedDensityLaws μ regular lo hi := by
  rintro P ⟨p, hp, hr, _hdist, hb⟩
  exact ⟨p, hp, hr, hb⟩

/-- Ignoring an independent marginal sample gives exactly the same error
quantile as the original single-sample estimator. -/
lemma quantile_ignore_second {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z) (N : ℕ)
    (f : (Fin N → Z × W) → ℝ) (hf : Measurable f) (t ξ : ℝ) :
    absoluteErrorQuantile (jointSampleLaw P Q N) (fun s => f s.1) t ξ =
      absoluteErrorQuantile (Measure.pi (fun _ : Fin N => (P : Measure _))) f t ξ := by
  unfold absoluteErrorQuantile
  congr 1
  funext a
  apply congrArg ENNReal.toReal
  exact (measurePreserving_fst
    (μ := Measure.pi (fun _ : Fin N => (P : Measure (Z × W))))
    (ν := Measure.pi (fun _ : Fin N => (Q : Measure Z)))).measure_preimage
      (measurableSet_le (hf.sub measurable_const).abs measurable_const).nullMeasurableSet

/-- The two-sample lower bound implies the same quantile lower bound for
one sample, with no change to its constant or confidence level. -/
lemma cs_quantile_le_single {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (targetLaw : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z)
    (N : ℕ) (hN : 0 < N) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (pairs : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (hgraph : ∀ PQ ∈ pairs, PQ.2 = targetLaw PQ.1) :
    csRiskAt χ ξ hξ N pairs ≤
      singleSampleQuantileRisk (fun P => χ P (targetLaw P)) N ξ
        {P | (P, targetLaw P) ∈ pairs} := by
  simp only [csRiskAt, dif_pos hN]
  apply le_iInf
  intro f
  apply iInf_le_of_le (⟨fun s => f.val s.1, f.property.comp measurable_fst⟩ :
    {f : JointSample Z W N → ℝ // Measurable f})
  apply iSup_le
  intro PQ
  have heq := hgraph PQ.val PQ.property
  have hmem : (PQ.val.1, targetLaw PQ.val.1) ∈ pairs := by
    rw [← heq]
    exact PQ.property
  apply le_iSup_of_le (⟨PQ.val.1, hmem⟩ : {P | (P, targetLaw P) ∈ pairs})
  dsimp only
  rw [quantile_ignore_second _ _ _ _ f.property, heq]

/-- The printed one-sample lower rate on a specified law class and nuisance
neighborhood. The last parameter specifies either vanishing radii with the
printed floor, or just vanishing radii. -/
def singleSampleLowerRate {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (laws : Set (ProbabilityMeasure (Z × W)))
    (Phat : ProbabilityMeasure (Z × W)) (ξ : ℝ) (quadratic : Bool)
    (radii : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, radii εγ εα → ∃ N₀ : ℕ,
    ∀ N ≥ N₀, 0 < N →
      ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) +
        (if quadratic then (εγ N : ℝ)^2 else 0) + (Real.sqrt N)⁻¹)) ≤
      singleSampleQuantileRisk (fun P => χ P (trainingMarginal P)) N ξ
        {P | (P, trainingMarginal P) ∈ fittedUncertaintyClass (noShiftLocalModel laws)
          γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ N) (εα N)}

lemma single_rate_of_cs_rate {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (small large : Set (ProbabilityMeasure (Z × W))) (hsub : small ⊆ large)
    (Phat : ProbabilityMeasure (Z × W)) (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1)
    (quadratic : Bool) (radii : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) → Prop)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0, radii εγ εα → ∃ N₀ : ℕ,
      ∀ N ≥ N₀, 0 < N →
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) +
          (if quadratic then (εγ N : ℝ)^2 else 0) + (Real.sqrt N)⁻¹)) ≤
        csRiskAt χ ξ hξ N (fittedUncertaintyClass (noShiftLocalModel small)
          γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ N) (εα N))) :
    singleSampleLowerRate χ γ α large Phat ξ quadratic radii := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro εγ εα hrad
  obtain ⟨N₀, h⟩ := h εγ εα hrad
  refine ⟨N₀, ?_⟩
  intro N hN hpos
  apply (h N hN hpos).trans
  apply (cs_quantile_le_single χ trainingMarginal N hpos ξ hξ _
    (fun _ hP => hP.1.2)).trans
  apply PlmConditionalCovarianceComponents.single_sample_risk_mono
  intro P hP
  exact ⟨⟨hsub hP.1.1, hP.1.2⟩, hP.2⟩

end Papers.GeneralFunctional.RevisedExamples
