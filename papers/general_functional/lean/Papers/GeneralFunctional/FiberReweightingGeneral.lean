module

public import Papers.GeneralFunctional.ConditionalMeanMultiplier
public import Papers.GeneralFunctional.AteFloorFree
public import Papers.GeneralFunctional.WadTargetComponents

/-!
# Covariate reweighting for a general outcome space

The version of `FiberReweighting.reweighting_direction_of_bounded_anchor` for an arbitrary outcome
space with a finite reference measure: the marginal density is the outcome integral of the joint
density.
Source: `sections/main/examples.tex`, paragraph "Removing the lower floor".
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FiberReweightingGeneral
open AEParametricRatePreserving ConditionalMeanMultiplier

variable {Z₁ Z₂ W : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

set_option maxHeartbeats 1600000 in
-- the proof assembles many measure-theoretic identities in one context
/-- For [an anchor law whose selected density is represented and bounded, with marginal density
between two positive constants](hyp:hp0,hp0eq,ha,hb,hpB,hkB) [in the model](hyp:hAnchor,hModelRep), [a bounded measurable
integrand whose conditional mean given the first coordinate is not almost everywhere
constant](hyp:hF,hFB,hNonconst), if [centred covariate-reweighting directions with bounded
multiplier are feasible](hyp:hJointOf), [the selected nuisances are unchanged when the anchor densities are
multiplied by a positive measurable function of the first coordinate](hyp:hScale) and [the target
at a model pair with the anchor's regression is the target-law mean of the integrand](hyp:hTarget),
then [the model has a nuisance-preserving parametric direction](goal). -/
lemma reweighting_direction_of_bounded_anchor
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μW]
    (hμ₂ : μ₂ ≠ 0)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W))
    (p0 : (Z₁ × Z₂) × W → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp0 : RepresentsDensity ((μ₁.prod μ₂).prod μW) Phat p0)
    (hp0eq : p0 =ᵐ[(μ₁.prod μ₂).prod μW] p Phat)
    (hpB : ∀ o, |p0 o| ≤ b)
    (hkB : ∀ z, a ≤ marginalDensity μW p0 z ∧ marginalDensity μW p0 z ≤ b)
    (hAnchor : (Phat,trainingMarginal Phat) ∈ model)
    (hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P (p P) ∧
      RepresentsDensity (μ₁.prod μ₂) Q (applicationDensity (μ₁.prod μ₂) (fun _ => True) Q))
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (F : Z₁ × Z₂ → ℝ) (CF : ℝ) (hF : Measurable F) (hFB : ∀ z, |F z| ≤ CF)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ₁,
      condMean μ₂ (marginalDensity μW p0) F x = c)
    (hJointOf : ∀ (ψ : Z₁ → ℝ) (B : ℝ), Measurable ψ → 0 < B → (∀ x, |ψ x| ≤ B) →
      let d : RawDirection (Z₁ × Z₂) W :=
        (fun o => ψ o.1.1 * p0 o,fun z => ψ z.1 * marginalDensity μW p0 z)
      FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
        (ReferenceDirectionNormComponents.referenceDensityGauge
          ((μ₁.prod μ₂).prod μW))
        (ReferenceDirectionNormComponents.referenceDensityGauge (μ₁.prod μ₂)) d →
      (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1).map Prod.fst =
        (μ₁.prod μ₂).withDensityᵥ d.2 →
      RawCentered μ₁ μ₂ μW d →
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW)
        (μ₁.prod μ₂) p (applicationDensity (μ₁.prod μ₂) (fun _ => True)) model
        Phat (trainingMarginal Phat)
        (((μ₁.prod μ₂).prod μW).withDensityᵥ d.1)
        ((μ₁.prod μ₂).withDensityᵥ d.2))
    (hScale : ∀ s : Z₁ → ℝ, Measurable s → (∀ z, 0 < s z) → ∀ P Q, (P,Q) ∈ model →
      p P =ᵐ[(μ₁.prod μ₂).prod μW] (fun o => s o.1.1 * p Phat o) →
      applicationDensity (μ₁.prod μ₂) (fun _ => True) Q =ᵐ[μ₁.prod μ₂]
        (fun z => s z.1 *
          applicationDensity (μ₁.prod μ₂) (fun _ => True) (trainingMarginal Phat) z) →
      Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ (p Phat) ∧
      Definitions.selectedAlpha valueα (p P)
          (applicationDensity (μ₁.prod μ₂) (fun _ => True) Q) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedAlpha valueα (p Phat)
          (applicationDensity (μ₁.prod μ₂) (fun _ => True) (trainingMarginal Phat)))
    (hTarget : ∀ P Q, (P,Q) ∈ model →
      Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ (p Phat) →
      χ P Q = ∫ z, F z ∂(Q : Measure (Z₁ × Z₂))) :
    NuisancePreservingParametricDirection μ₁ μ₂ μW p
      (applicationDensity (μ₁.prod μ₂) (fun _ => True)) Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μ₁.prod μ₂).prod μW))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μ₁.prod μ₂))
      valueγ valueα χ model := by
  classical
  let μ := (μ₁.prod μ₂).prod μW
  let ν := μ₁.prod μ₂
  let q := applicationDensity ν (fun _ => True)
  let Qhat := trainingMarginal Phat
  let k : Z₁ × Z₂ → ℝ := marginalDensity μW p0
  have hq : RepresentsDensity ν Qhat k :=
    GeneralUpperBiasComponents.marginal_represents ν μW Phat p0 hp0
  have hkAE : k =ᵐ[ν] q Qhat :=
    (ApplicationDensityComponents.application_density_ae ν (fun _ => True) Qhat k hq).symm
  have hkMeas : Measurable k := hq.1
  let θ : ℝ := ∫ z, condMean μ₂ k F z.1 ∂(Qhat : Measure (Z₁ × Z₂))
  let ψ : Z₁ → ℝ := fun x => condMean μ₂ k F x - θ
  have hMult : Measurable ψ ∧ (∀ x, |ψ x| ≤ |CF| + |θ|) ∧
      (∫ z, ψ z.1 ∂(Qhat : Measure (Z₁ × Z₂))) = 0 ∧
      (∫ z, F z * (ψ z.1 * k z) ∂ν) ≠ 0 :=
    multiplier μ₁ μ₂ Qhat k F a b CF hq ha hkB hF hFB hμ₂ hNonconst
  obtain ⟨hψ,hψB,hψ0Q,hκ⟩ := hMult
  let d : RawDirection (Z₁ × Z₂) W := (fun o => ψ o.1.1 * p0 o,fun z => ψ z.1 * k z)
  have hdG : Measurable d.1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hp0.1
  have hdK : Measurable d.2 := (hψ.comp measurable_fst).mul hkMeas
  let Cb := (|CF| + |θ|) * b + 1
  have hθ0 : 0 ≤ |CF| + |θ| := by positivity
  have hCb : 0 < Cb := by positivity
  have hDG : ∀ o, |d.1 o| ≤ Cb := by
    intro o
    change |ψ o.1.1 * p0 o| ≤ Cb
    rw [abs_mul]
    have hpo : |p0 o| ≤ b := hpB o
    have := mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hθ0
    change |ψ o.1.1| * |p0 o| ≤ (|CF| + |θ|) * b + 1
    linarith
  have hDK : ∀ z, |d.2 z| ≤ Cb := by
    intro z
    change |ψ z.1 * k z| ≤ Cb
    rw [abs_mul]
    have hkz : |k z| ≤ b := by
      rw [abs_of_nonneg (ha.le.trans (hkB z).1)]
      exact (hkB z).2
    have := mul_le_mul (hψB z.1) hkz (abs_nonneg _) hθ0
    change |ψ z.1| * |k z| ≤ (|CF| + |θ|) * b + 1
    linarith
  have hFinite := AteRawDirectionComponents.bounded_direction_finite_gauge μ ν d hdG hdK Cb
    (ae_of_all _ hDG) (ae_of_all _ hDK)
  have hψQ : (∫ z, ψ z.1 ∂(Qhat : Measure (Z₁ × Z₂))) =
      ∫ o, ψ o.1.1 ∂(Phat : Measure ((Z₁ × Z₂) × W)) :=
    integral_map measurable_fst.aemeasurable (hψ.comp measurable_fst).aestronglyMeasurable
  have hG0val : (∫ o, d.1 o ∂μ) = 0 := by
    rw [← hψ0Q,hψQ]
    exact (GeneralUpperBiasComponents.represented_integral μ Phat p0 (fun o => ψ o.1.1) hp0).symm
  have hK0val : (∫ z, d.2 z ∂ν) = 0 := by
    rw [← hψ0Q]
    exact (GeneralUpperBiasComponents.represented_integral ν Qhat k (fun z => ψ z.1) hq).symm
  have hCentered : RawCentered μ₁ μ₂ μW d := by
    constructor
    · rw [withDensityᵥ_apply hFinite.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hG0val
    · rw [withDensityᵥ_apply hFinite.2.2.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hK0val
  have hProj : (μ.withDensityᵥ d.1).map Prod.fst = ν.withDensityᵥ d.2 := by
    rw [Papers.GeneralFunctional.signed_density_marginal μ₁ μ₂ μW
      d.1 hFinite.2.1]
    congr 1
    funext z
    exact integral_const_mul (ψ z.1) (fun w => p0 (z,w))
  have hBψ : 0 < |CF| + |θ| + 1 := by positivity
  have hJoint0 := hJointOf ψ (|CF| + |θ| + 1) hψ hBψ (fun x => (hψB x).trans (by linarith))
    hFinite hProj hCentered
  have hpPhatM : Measurable (p Phat) := (hModelRep Phat Qhat hAnchor).1.1
  have hdEq : (fun o : (Z₁ × Z₂) × W => ψ o.1.1 * p0 o) =ᵐ[μ] fun o => ψ o.1.1 * p Phat o :=
    hp0eq.mono fun o ho => by change ψ o.1.1 * p0 o = ψ o.1.1 * p Phat o; rw [ho]
  have hFinite' : FiniteRawDirection μ ν
      (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      (fun o => ψ o.1.1 * p Phat o,fun z => ψ z.1 * k z) :=
    AteRawDirectionComponents.bounded_direction_finite_gauge μ ν
      (fun o => ψ o.1.1 * p Phat o,fun z => ψ z.1 * k z)
      ((hψ.comp (measurable_fst.comp measurable_fst)).mul hpPhatM) hdK Cb
      (hp0eq.mono fun o ho => by
        change |ψ o.1.1 * p Phat o| ≤ Cb
        rw [← ho]
        exact hDG o)
      (ae_of_all _ hDK)
  have hJoint : Definitions.JointPerturbation μ ν p q model Phat Qhat
      (μ.withDensityᵥ (fun o => ψ o.1.1 * p Phat o)) (ν.withDensityᵥ (fun z => ψ z.1 * k z)) := by
    rw [← WithDensityᵥEq.congr_ae hdEq]
    exact hJoint0
  have hScale' : ∀ s : Z₁ → ℝ, Measurable s → (∀ z, 0 < s z) → ∀ P Q, (P,Q) ∈ model →
      p P =ᵐ[μ] (fun o => s o.1.1 * p Phat o) →
      q Q =ᵐ[ν] (fun z => s z.1 * q Qhat z) →
      Definitions.selectedGamma valueγ (p P) =ᵐ[ν] Definitions.selectedGamma valueγ (p Phat) ∧
      Definitions.selectedAlpha valueα (p P) (q Q) =ᵐ[ν]
        Definitions.selectedAlpha valueα (p Phat) (q Qhat) := hScale
  exact ReweightingDirection.preserving_direction_of_reweighting
    μ₁ μ₂ μW p q model Phat Qhat
    (ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (ReferenceDirectionNormComponents.referenceDensityGauge ν)
    valueγ valueα χ ψ k F (|CF| + |θ|) CF hψ hψB hFinite' hJoint hkAE hAnchor hModelRep hScale'
    hTarget hF hFB hκ

end Papers.GeneralFunctional.FiberReweightingGeneral
