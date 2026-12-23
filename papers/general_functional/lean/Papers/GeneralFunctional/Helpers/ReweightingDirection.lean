module

public import Papers.GeneralFunctional.Helpers.AEParametricRatePreserving
public import Papers.GeneralFunctional.GeneralUpperBiasComponents
public import Papers.GeneralFunctional.Case1FeasibilityComponents
public import Papers.GeneralFunctional.DensityPresentationComponents

/-!
# The covariate-reweighting direction is nuisance-preserving

For a bounded function `ψ` of the first covariate coordinate, the covariate-reweighting direction
has training density `ψ(z₁) p̂(o)` and target density `ψ(z₁) q̂(z)`.  Along its path the anchor
densities are multiplied by `1 + t ψ(z₁)`.  If the selected nuisances do not change under such a
multiplication, and the target of a law pair with the anchor's regression is the expectation of a
fixed bounded function under the target law, then the direction is a nuisance-preserving
parametric direction as soon as the first-order change of that expectation is nonzero.
Source: `sections/main/examples.tex`, paragraph "Removing the lower floor".
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ReweightingDirection
open AEParametricRatePreserving

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]

set_option maxHeartbeats 1600000 in
/-- For [reference measures](hyp:μ₁,μ₂,μW), [density selectors](hyp:p,q), [a model](hyp:model),
[anchor laws](hyp:Phat,Qhat), [direction norms](hyp:normG,normK), [nuisance slice
maps](hyp:valueγ,valueα), [a target](hyp:χ), [a bounded measurable multiplier of the first
coordinate](hyp:ψ,B,hψ,hψB), [a version of the anchor target density](hyp:k,hk) and [a bounded
measurable integrand](hyp:F,CF,hF,hFB): if [the reweighting direction is finite](hyp:hFinite) and
[feasible](hyp:hJoint), [model members are represented by their selected
densities](hyp:hModelRep), [the selected nuisances are unchanged when the anchor densities are
multiplied by a positive measurable function of the first coordinate](hyp:hScale), [the target at
a model pair with the anchor's regression is the expectation of the integrand under the target
law](hyp:hTarget), and [the first-order change of that expectation along the direction is
nonzero](hyp:hκ), then [the model has a nuisance-preserving parametric direction](goal). -/
lemma preserving_direction_of_reweighting
    (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
    [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
    (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
    (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
    (model : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂)))
    (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
    (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
    (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
    (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
    (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
    (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)
    (ψ : Z₁ → ℝ) (k F : Z₁ × Z₂ → ℝ) (B CF : ℝ)
    (hψ : Measurable ψ) (hψB : ∀ z, |ψ z| ≤ B)
    (hFinite : FiniteRawDirection ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK
      (fun o => ψ o.1.1 * p Phat o, fun z => ψ z.1 * k z))
    (hJoint : Definitions.JointPerturbation ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) p q model
      Phat Qhat
      (((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * p Phat o))
      ((μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)))
    (hk : k =ᵐ[μ₁.prod μ₂] q Qhat)
    (hAnchor : (Phat,Qhat) ∈ model)
    (hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity ((μ₁.prod μ₂).prod μW) P (p P) ∧ RepresentsDensity (μ₁.prod μ₂) Q (q Q))
    (hScale : ∀ s : Z₁ → ℝ, Measurable s → (∀ z, 0 < s z) → ∀ P Q, (P,Q) ∈ model →
      p P =ᵐ[(μ₁.prod μ₂).prod μW] (fun o => s o.1.1 * p Phat o) →
      q Q =ᵐ[μ₁.prod μ₂] (fun z => s z.1 * q Qhat z) →
      Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ (p Phat) ∧
      Definitions.selectedAlpha valueα (p P) (q Q) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedAlpha valueα (p Phat) (q Qhat))
    (hTarget : ∀ P Q, (P,Q) ∈ model →
      Definitions.selectedGamma valueγ (p P) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ (p Phat) →
      χ P Q = ∫ z, F z ∂(Q : Measure (Z₁ × Z₂)))
    (hF : Measurable F) (hFB : ∀ z, |F z| ≤ CF)
    (hκ : (∫ z, F z * (ψ z.1 * k z) ∂(μ₁.prod μ₂)) ≠ 0) :
    NuisancePreservingParametricDirection μ₁ μ₂ μW p q Phat Qhat normG normK valueγ valueα χ
      model := by
  classical
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ (fun o => ψ o.1.1 * p Phat o)
  let K := (μ₁.prod μ₂).withDensityᵥ (fun z => ψ z.1 * k z)
  have hRepHat := hModelRep Phat Qhat hAnchor
  obtain ⟨r,hr,hPath⟩ := hJoint.path
  let c := min r (1/(2*(|B|+1)))
  have hBpos : 0 < 2*(|B|+1) := by positivity
  have hc : 0 < c := lt_min hr (div_pos one_pos hBpos)
  have hpos : ∀ t : ℝ, |t| ≤ c → ∀ z, 0 < 1 + t*ψ z := by
    intro t ht z
    have ht' : |t| ≤ 1/(2*(|B|+1)) := ht.trans (min_le_right _ _)
    have hψz : |ψ z| ≤ |B|+1 := (hψB z).trans ((le_abs_self B).trans (by linarith))
    have hprod : |t*ψ z| ≤ 1/2 := by
      rw [abs_mul]
      calc |t| * |ψ z| ≤ (1/(2*(|B|+1))) * (|B|+1) :=
            mul_le_mul ht' hψz (abs_nonneg _) (by positivity)
        _ = 1/2 := by field_simp
    have := (abs_le.mp hprod).1
    linarith
  have key : ∀ t : ℝ, |t| ≤ c →
      (signedPathLaw Phat G t,signedPathLaw Qhat K t) ∈ model ∧
      p (signedPathLaw Phat G t) =ᵐ[(μ₁.prod μ₂).prod μW]
        (fun o => (1 + t*ψ o.1.1) * p Phat o) ∧
      q (signedPathLaw Qhat K t) =ᵐ[μ₁.prod μ₂] (fun z => (1 + t*ψ z.1) * q Qhat z) ∧
      q (signedPathLaw Qhat K t) =ᵐ[μ₁.prod μ₂] (fun z => q Qhat z + t*(ψ z.1 * k z)) := by
    intro t ht
    obtain ⟨P,Q,hP,hQ,hMem,_,_⟩ := hPath t (ht.trans (min_le_left _ _))
    have hEqP : signedPathLaw Phat G t = P :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _
        ((signedPathLaw_realizes Phat G t ⟨P,hP⟩).trans hP.symm)
    have hEqQ : signedPathLaw Qhat K t = Q :=
      Case1FeasibilityComponents.probability_eq_of_signed _ _
        ((signedPathLaw_realizes Qhat K t ⟨Q,hQ⟩).trans hQ.symm)
    rw [hEqP,hEqQ]
    have hRep := hModelRep P Q hMem
    have hpA := DensityPresentationComponents.density_ae_eq_of_signed_affine
      ((μ₁.prod μ₂).prod μW) Phat P (p Phat) (p P) (fun o => ψ o.1.1 * p Phat o)
      hRepHat.1 hRep.1 hFinite.2.1 t hP
    have hqA := DensityPresentationComponents.density_ae_eq_of_signed_affine
      (μ₁.prod μ₂) Qhat Q (q Qhat) (q Q) (fun z => ψ z.1 * k z)
      hRepHat.2 hRep.2 hFinite.2.2.2.1 t hQ
    refine ⟨hMem,?_,?_,hqA⟩
    · filter_upwards [hpA] with o ho
      rw [ho]
      ring
    · filter_upwards [hqA,hk] with z hz hkz
      rw [hz,hkz]
      ring
  have hInv : ∀ t : ℝ, |t| ≤ c →
      Definitions.selectedGamma valueγ (p (signedPathLaw Phat G t)) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedGamma valueγ (p Phat) ∧
      Definitions.selectedAlpha valueα (p (signedPathLaw Phat G t))
        (q (signedPathLaw Qhat K t)) =ᵐ[μ₁.prod μ₂]
        Definitions.selectedAlpha valueα (p Phat) (q Qhat) := by
    intro t ht
    obtain ⟨hMem,hpt,hqt,_⟩ := key t ht
    exact hScale (fun z => 1 + t*ψ z) (measurable_const.add (measurable_const.mul hψ))
      (hpos t ht) _ _ hMem hpt hqt
  have hFbdd : ∀ᵐ z ∂(μ₁.prod μ₂), ‖F z‖ ≤ CF :=
    Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hFB z
  have hqI : Integrable (q Qhat) (μ₁.prod μ₂) :=
    DensityPresentationComponents.represented_density_integrable _ Qhat _ hRepHat.2
  have hFq : Integrable (fun z => F z * q Qhat z) (μ₁.prod μ₂) :=
    hqI.bdd_mul hF.aestronglyMeasurable hFbdd
  have hFk : Integrable (fun z => F z * (ψ z.1 * k z)) (μ₁.prod μ₂) :=
    hFinite.2.2.2.1.bdd_mul hF.aestronglyMeasurable hFbdd
  let κ := ∫ z, F z * (ψ z.1 * k z) ∂(μ₁.prod μ₂)
  let A := ∫ z, F z * q Qhat z ∂(μ₁.prod μ₂)
  have hValue : ∀ t : ℝ, |t| ≤ c →
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat K t) = A + t*κ := by
    intro t ht
    obtain ⟨hMem,_,_,hqA⟩ := key t ht
    rw [hTarget _ _ hMem (hInv t ht).1,
      GeneralUpperBiasComponents.represented_integral (μ₁.prod μ₂) _ _ F (hModelRep _ _ hMem).2]
    have hcongr : (fun z => F z * q (signedPathLaw Qhat K t) z) =ᵐ[μ₁.prod μ₂]
        (fun z => F z * q Qhat z + t*(F z * (ψ z.1 * k z))) := by
      filter_upwards [hqA] with z hz
      rw [hz]
      ring
    rw [integral_congr_ae hcongr,integral_add hFq (hFk.const_mul t),integral_const_mul]
  have hDeriv : HasDerivAt
      (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat K t)) κ 0 := by
    have hAff : HasDerivAt (fun t : ℝ => A + t*κ) κ 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const κ).const_add A
      rw [one_mul] at h
      exact h
    refine hAff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -c < (0 : ℝ) by linarith) hc] with t ht
    exact hValue t (abs_lt.mpr ht).le
  refine ⟨(fun o => ψ o.1.1 * p Phat o, fun z => ψ z.1 * k z),⟨hFinite,hJoint,?_⟩,c,hc,hInv⟩
  change deriv (fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat K t)) 0 ≠ 0
  rw [hDeriv.deriv]
  exact hκ

end Papers.GeneralFunctional.ReweightingDirection
