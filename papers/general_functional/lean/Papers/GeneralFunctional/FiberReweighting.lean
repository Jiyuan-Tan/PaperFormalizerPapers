module

public import Papers.GeneralFunctional.ConditionalMeanMultiplier
public import Papers.GeneralFunctional.AteFloorFree
public import Papers.GeneralFunctional.WadTargetComponents

/-!
# Covariate-reweighting directions for a binary response and a general treatment space

For an anchor law of covariates, a treatment in a finite reference space and a binary response,
with selected anchor density between two positive constants, and a bounded integrand `F` whose
conditional mean given the covariate is not almost everywhere constant, the direction that
multiplies the anchor density by that conditional mean minus its mean is a nuisance-preserving
parametric direction, as soon as bounded centred directions are feasible in the model, the
selected nuisances are unchanged under covariate-only rescaling, and the target equals the
target-law mean of `F` whenever the regression nuisance equals the anchor's.
Source: `sections/main/examples.tex`, paragraph "Removing the lower floor".
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.FiberReweighting
open AEParametricRatePreserving ConditionalMeanMultiplier

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

set_option maxHeartbeats 1600000 in
-- the proof assembles many measure-theoretic identities in one context
/-- For [an anchor law whose selected density is represented and lies between two positive
constants](hyp:hp0,hp0eq,ha,hb,hpB) [in the model](hyp:hAnchor,hModelRep), [a bounded measurable
integrand whose conditional mean given the first coordinate is not almost everywhere
constant](hyp:hF,hFB,hNonconst), if [centred covariate-reweighting directions with bounded
multiplier are feasible](hyp:hJointOf), [the selected nuisances are unchanged when the anchor densities are
multiplied by a positive measurable function of the first coordinate](hyp:hScale) and [the target
at a model pair with the anchor's regression is the target-law mean of the integrand](hyp:hTarget),
then [the model has a nuisance-preserving parametric direction](goal). -/
lemma reweighting_direction_of_bounded_anchor
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₂ : μ₂ ≠ 0)
    (p : ProbabilityMeasure ((Z₁ × Z₂) × Bool) → (Z₁ × Z₂) × Bool → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × Bool) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × Bool))
    (p0 : (Z₁ × Z₂) × Bool → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp0 : RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure Bool)) Phat p0)
    (hp0eq : p0 =ᵐ[(μ₁.prod μ₂).prod (Measure.count : Measure Bool)] p Phat)
    (hpB : ∀ o, a ≤ p0 o ∧ p0 o ≤ b)
    (hAnchor : (Phat,trainingMarginal Phat) ∈ model)
    (hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity ((μ₁.prod μ₂).prod (Measure.count : Measure Bool)) P (p P) ∧
      RepresentsDensity (μ₁.prod μ₂) Q (applicationDensity (μ₁.prod μ₂) (fun _ => True) Q))
    (valueγ : Z₁ → (Z₂ × Bool → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × Bool → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × Bool) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (F : Z₁ × Z₂ → ℝ) (CF : ℝ) (hF : Measurable F) (hFB : ∀ z, |F z| ≤ CF)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ₁,
      condMean μ₂ (fun z => p0 (z,false) + p0 (z,true)) F x = c)
    (hJointOf : ∀ (ψ : Z₁ → ℝ) (B : ℝ), Measurable ψ → 0 < B → (∀ x, |ψ x| ≤ B) →
      let d : RawDirection (Z₁ × Z₂) Bool :=
        (fun o => ψ o.1.1 * p0 o,fun z => ψ z.1 * (p0 (z,false) + p0 (z,true)))
      FiniteRawDirection ((μ₁.prod μ₂).prod (Measure.count : Measure Bool)) (μ₁.prod μ₂)
        (ReferenceDirectionNormComponents.referenceDensityGauge
          ((μ₁.prod μ₂).prod (Measure.count : Measure Bool)))
        (ReferenceDirectionNormComponents.referenceDensityGauge (μ₁.prod μ₂)) d →
      (((μ₁.prod μ₂).prod (Measure.count : Measure Bool)).withDensityᵥ d.1).map Prod.fst =
        (μ₁.prod μ₂).withDensityᵥ d.2 →
      RawCentered μ₁ μ₂ (Measure.count : Measure Bool) d →
      Definitions.JointPerturbation ((μ₁.prod μ₂).prod (Measure.count : Measure Bool))
        (μ₁.prod μ₂) p (applicationDensity (μ₁.prod μ₂) (fun _ => True)) model
        Phat (trainingMarginal Phat)
        (((μ₁.prod μ₂).prod (Measure.count : Measure Bool)).withDensityᵥ d.1)
        ((μ₁.prod μ₂).withDensityᵥ d.2))
    (hScale : ∀ s : Z₁ → ℝ, Measurable s → (∀ z, 0 < s z) → ∀ P Q, (P,Q) ∈ model →
      p P =ᵐ[(μ₁.prod μ₂).prod (Measure.count : Measure Bool)] (fun o => s o.1.1 * p Phat o) →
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
    NuisancePreservingParametricDirection μ₁ μ₂ (Measure.count : Measure Bool) p
      (applicationDensity (μ₁.prod μ₂) (fun _ => True)) Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μ₁.prod μ₂).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μ₁.prod μ₂))
      valueγ valueα χ model := by
  classical
  let μ := (μ₁.prod μ₂).prod (Measure.count : Measure Bool)
  let ν := μ₁.prod μ₂
  let q := applicationDensity ν (fun _ => True)
  let Qhat := trainingMarginal Phat
  let k : Z₁ × Z₂ → ℝ := fun z => p0 (z,false) + p0 (z,true)
  have hMarg := GeneralUpperBiasComponents.marginal_represents ν (Measure.count : Measure Bool)
    Phat p0 hp0
  have hkEq : marginalDensity (Measure.count : Measure Bool) p0 = k := by
    funext z
    exact WadTargetComponents.binary_marginal_formula p0 z
  have hq : RepresentsDensity ν Qhat k := by
    rw [← hkEq]
    exact hMarg
  have hkAE : k =ᵐ[ν] q Qhat :=
    (ApplicationDensityComponents.application_density_ae ν (fun _ => True) Qhat k hq).symm
  have hkMeas : Measurable k := hq.1
  have hkB : ∀ z, 2*a ≤ k z ∧ k z ≤ 2*b := fun z =>
    ⟨by change 2*a ≤ p0 (z,false) + p0 (z,true); linarith [(hpB (z,false)).1,(hpB (z,true)).1],
     by change p0 (z,false) + p0 (z,true) ≤ 2*b; linarith [(hpB (z,false)).2,(hpB (z,true)).2]⟩
  let θ : ℝ := ∫ z, condMean μ₂ k F z.1 ∂(Qhat : Measure (Z₁ × Z₂))
  let ψ : Z₁ → ℝ := fun x => condMean μ₂ k F x - θ
  have hMult : Measurable ψ ∧ (∀ x, |ψ x| ≤ |CF| + |θ|) ∧
      (∫ z, ψ z.1 ∂(Qhat : Measure (Z₁ × Z₂))) = 0 ∧
      (∫ z, F z * (ψ z.1 * k z) ∂ν) ≠ 0 :=
    multiplier μ₁ μ₂ Qhat k F (2*a) (2*b) CF hq (by positivity) hkB hF hFB hμ₂ hNonconst
  obtain ⟨hψ,hψB,hψ0Q,hκ⟩ := hMult
  let d : RawDirection (Z₁ × Z₂) Bool := (fun o => ψ o.1.1 * p0 o,fun z => ψ z.1 * k z)
  have hdG : Measurable d.1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hp0.1
  have hdK : Measurable d.2 := (hψ.comp measurable_fst).mul hkMeas
  let Cb := (|CF| + |θ|) * (2*b) + 1
  have hθ0 : 0 ≤ |CF| + |θ| := by positivity
  have hCb : 0 < Cb := by positivity
  have hDG : ∀ o, |d.1 o| ≤ Cb := by
    intro o
    change |ψ o.1.1 * p0 o| ≤ Cb
    rw [abs_mul]
    have hpo : |p0 o| ≤ 2*b := by
      rw [abs_of_nonneg (ha.le.trans (hpB o).1)]
      linarith [(hpB o).2]
    have := mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hθ0
    change |ψ o.1.1| * |p0 o| ≤ (|CF| + |θ|) * (2*b) + 1
    linarith
  have hDK : ∀ z, |d.2 z| ≤ Cb := by
    intro z
    change |ψ z.1 * k z| ≤ Cb
    rw [abs_mul]
    have hkz : |k z| ≤ 2*b := by
      rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ 2*a).trans (hkB z).1)]
      exact (hkB z).2
    have := mul_le_mul (hψB z.1) hkz (abs_nonneg _) hθ0
    change |ψ z.1| * |k z| ≤ (|CF| + |θ|) * (2*b) + 1
    linarith
  have hFinite := AteRawDirectionComponents.bounded_direction_finite_gauge μ ν d hdG hdK Cb
    (ae_of_all _ hDG) (ae_of_all _ hDK)
  have hψQ : (∫ z, ψ z.1 ∂(Qhat : Measure (Z₁ × Z₂))) =
      ∫ o, ψ o.1.1 ∂(Phat : Measure ((Z₁ × Z₂) × Bool)) :=
    integral_map measurable_fst.aemeasurable (hψ.comp measurable_fst).aestronglyMeasurable
  have hG0val : (∫ o, d.1 o ∂μ) = 0 := by
    rw [← hψ0Q,hψQ]
    exact (GeneralUpperBiasComponents.represented_integral μ Phat p0 (fun o => ψ o.1.1) hp0).symm
  have hK0val : (∫ z, d.2 z ∂ν) = 0 := by
    rw [← hψ0Q]
    exact (GeneralUpperBiasComponents.represented_integral ν Qhat k (fun z => ψ z.1) hq).symm
  have hCentered : RawCentered μ₁ μ₂ (Measure.count : Measure Bool) d := by
    constructor
    · rw [withDensityᵥ_apply hFinite.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hG0val
    · rw [withDensityᵥ_apply hFinite.2.2.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hK0val
  have hProj : (μ.withDensityᵥ d.1).map Prod.fst = ν.withDensityᵥ d.2 := by
    rw [Papers.GeneralFunctional.signed_density_marginal μ₁ μ₂ (Measure.count : Measure Bool)
      d.1 hFinite.2.1]
    congr 1
    funext z
    have hCount (f : Bool → ℝ) : (∫ w, f w ∂(Measure.count : Measure Bool)) = f false + f true := by
      norm_num [integral_count,Fintype.univ_bool]
      ring
    rw [hCount]
    change ψ z.1 * p0 (z,false) + ψ z.1 * p0 (z,true) = ψ z.1 * (p0 (z,false) + p0 (z,true))
    ring
  have hBψ : 0 < |CF| + |θ| + 1 := by positivity
  have hJoint0 := hJointOf ψ (|CF| + |θ| + 1) hψ hBψ (fun x => (hψB x).trans (by linarith))
    hFinite hProj hCentered
  have hpPhatM : Measurable (p Phat) := (hModelRep Phat Qhat hAnchor).1.1
  have hdEq : (fun o : (Z₁ × Z₂) × Bool => ψ o.1.1 * p0 o) =ᵐ[μ] fun o => ψ o.1.1 * p Phat o :=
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
    μ₁ μ₂ (Measure.count : Measure Bool) p q model Phat Qhat
    (ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (ReferenceDirectionNormComponents.referenceDensityGauge ν)
    valueγ valueα χ ψ k F (|CF| + |θ|) CF hψ hψB hFinite' hJoint hkAE hAnchor hModelRep hScale'
    hTarget hF hFB hκ

end Papers.GeneralFunctional.FiberReweighting
