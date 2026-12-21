module

public import Papers.GeneralFunctional.AteConcreteApplicationComponents
public import Papers.GeneralFunctional.CompactUniformReferenceComponents
public import Papers.GeneralFunctional.Helpers.ParametricRatePreservingStrict
public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree
public import Papers.GeneralFunctional.Helpers.ReweightingDirection

/-!
# The ATE example without the lower floor on the radii

If the anchor's conditional effect `g(1,x) - g(0,x)` is not almost everywhere constant, the
covariate-reweighting direction with multiplier "conditional effect minus its mean" is a
nuisance-preserving parametric direction of the ATE model, and the lower rate of the ATE example
holds for all vanishing radius sequences.
Source: `sections/main/examples.tex`, Theorem `thm:ate`, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AteFloorFree
open AEParametricRatePreserving

variable {X : Type*} [MeasurableSpace X]

/-- For [a raw density of covariates, binary treatment and binary response](hyp:p) and
[a covariate](hyp:x), [the conditional effect is the treated arm mean minus the control arm
mean](goal). -/
noncomputable def binaryArmContrast (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  binaryArmMean p true x - binaryArmMean p false x

/-- [The conditional effect of a measurable density is measurable](goal), for
[a measurable density](hyp:hp). -/
lemma binaryArmContrast_measurable (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (binaryArmContrast p) := by
  have hcell : ∀ d y, Measurable fun x : X => p ((x,d),y) := fun d y =>
    hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  unfold binaryArmContrast binaryArmMean
  exact ((hcell true true).div ((hcell true false).add (hcell true true))).sub
    ((hcell false true).div ((hcell false false).add (hcell false true)))

/-- If [a density equals the anchor density times a positive function of the covariate almost
everywhere](hyp:hs,hp), then [the binary regression and the binary auxiliary nuisance computed
from it equal those of the anchor almost everywhere](goal). -/
lemma binary_scale_invariance (μX : Measure X) [SFinite μX]
    (phat pP : (X × Bool) × Bool → ℝ) (qhat qQ : X × Bool → ℝ) (s : X → ℝ)
    (hs : ∀ x, 0 < s x)
    (hp : pP =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)]
      (fun o => s o.1.1 * phat o)) :
    Definitions.selectedGamma binaryGammaSlice pP =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedGamma binaryGammaSlice phat ∧
    Definitions.selectedAlpha binaryAlphaSlice pP qQ =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedAlpha binaryAlphaSlice phat qhat := by
  have hp' : ∀ᵐ o ∂(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool),
      pP o = s o.1.1 * phat o := hp
  have h1 : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), ∀ y, pP (z,y) = s z.1 * phat (z,y) :=
    (Measure.ae_ae_of_ae_prod hp').mono fun z hz => Measure.ae_count_iff.mp hz
  have h2 : ∀ᵐ x ∂μX, ∀ d y, pP ((x,d),y) = s x * phat ((x,d),y) :=
    (Measure.ae_ae_of_ae_prod h1).mono fun x hx => Measure.ae_count_iff.mp hx
  have h3 : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      ∀ d y, pP ((z.1,d),y) = s z.1 * phat ((z.1,d),y) :=
    (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae h2
  constructor
  · filter_upwards [h3] with z hz
    change pP ((z.1,z.2),true) / (pP ((z.1,z.2),false) + pP ((z.1,z.2),true)) =
      phat ((z.1,z.2),true) / (phat ((z.1,z.2),false) + phat ((z.1,z.2),true))
    rw [hz z.2 true,hz z.2 false,← mul_add,mul_div_mul_left _ _ (hs z.1).ne']
  · filter_upwards [h3] with z hz
    change (if z.2 then (1 : ℝ) else -1) *
        (pP ((z.1,false),false) + pP ((z.1,false),true) + pP ((z.1,true),false) +
          pP ((z.1,true),true)) / (pP ((z.1,z.2),false) + pP ((z.1,z.2),true)) =
      (if z.2 then (1 : ℝ) else -1) *
        (phat ((z.1,false),false) + phat ((z.1,false),true) + phat ((z.1,true),false) +
          phat ((z.1,true),true)) / (phat ((z.1,z.2),false) + phat ((z.1,z.2),true))
    rw [hz false false,hz false true,hz true false,hz true true,hz z.2 false,hz z.2 true]
    have key : ∀ c σ a1 a2 a3 a4 b1 b2 : ℝ, c ≠ 0 →
        σ * (c*a1 + c*a2 + c*a3 + c*a4) / (c*b1 + c*b2) = σ * (a1+a2+a3+a4) / (b1+b2) := by
      intro c σ a1 a2 a3 a4 b1 b2 hc
      rw [show σ * (c*a1 + c*a2 + c*a3 + c*a4) = c * (σ * (a1+a2+a3+a4)) by ring,
        show c*b1 + c*b2 = c*(b1+b2) by ring,mul_div_mul_left _ _ hc]
    exact key _ _ _ _ _ _ _ _ (hs z.1).ne'

/-- If [a regression function equals the anchor's binary regression almost everywhere](hyp:hγ)
and [the target law is dominated by the reference](hyp:hQ), then [the arm-contrast moment under
the target law is the expectation of the anchor's conditional effect](goal). -/
lemma binary_contrast_integral (μX : Measure X) [SFinite μX]
    (phat : (X × Bool) × Bool → ℝ) (γP : X × Bool → ℝ) (Q : ProbabilityMeasure (X × Bool))
    (hQ : (Q : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool))
    (hγ : γP =ᵐ[μX.prod (Measure.count : Measure Bool)]
      Definitions.selectedGamma binaryGammaSlice phat) :
    (∫ z, armContrastMap z γP ∂(Q : Measure (X × Bool))) =
      ∫ z, binaryArmContrast phat z.1 ∂(Q : Measure (X × Bool)) := by
  have hγ' : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      γP z = Definitions.selectedGamma binaryGammaSlice phat z := hγ
  have h2 : ∀ᵐ x ∂μX, ∀ d, γP (x,d) = Definitions.selectedGamma binaryGammaSlice phat (x,d) :=
    (Measure.ae_ae_of_ae_prod hγ').mono fun x hx => Measure.ae_count_iff.mp hx
  have h3 : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool),
      ∀ d, γP (z.1,d) = Definitions.selectedGamma binaryGammaSlice phat (z.1,d) :=
    (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae h2
  apply integral_congr_ae
  filter_upwards [hQ.ae_le h3] with z hz
  change γP (z.1,true) - γP (z.1,false) = binaryArmContrast phat z.1
  rw [hz true,hz false]
  rfl

set_option maxHeartbeats 1600000 in
/-- Under [the ATE anchor conditions](hyp:hp,hc,hOverlap,hMarginal,hr), if [the anchor's
conditional effect is not almost everywhere constant](hyp:hNonconst), [the ATE model has a
nuisance-preserving parametric direction](goal): the covariate-reweighting direction whose
multiplier is the conditional effect minus its mean. -/
lemma binary_reweighting_direction
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hr : 0 < r)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, binaryArmContrast phat x = a) :
    let l := lX*c^2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    NuisancePreservingParametricDirection μX (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) p q Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge
        (μX.prod (Measure.count : Measure Bool)))
      binaryGammaSlice binaryAlphaSlice χ model := by
  classical
  dsimp only
  let l := lX*c^2
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity ν (fun _ => True)
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let τ := binaryArmContrast phat
  let θ := ∫ o, τ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool))
  let ψ : X → ℝ := fun x => τ x - θ
  let k : X × Bool → ℝ := fun z => phat (z,false) + phat (z,true)
  have hl : 0 < l := mul_pos hMarginal.1 (sq_pos_of_pos hc.1)
  have hu : 0 < uX := hMarginal.2.1
  have hCells := AteApplicationComponents.anchor_binary_cell_bounds phat c lX uX hc hOverlap
    hMarginal
  have hSelf : p Phat = phat := by simp [p,binaryPresentation,anchoredApplicationDensity]
  have hτ : Measurable τ := binaryArmContrast_measurable phat hp.1
  have hτB : ∀ x, |τ x| ≤ 1 := by
    intro x
    have h1 := hOverlap.2 true x
    have h0 := hOverlap.2 false x
    change |binaryArmMean phat true x - binaryArmMean phat false x| ≤ 1
    exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.1]⟩
  have hψ : Measurable ψ := hτ.sub measurable_const
  have hψB : ∀ x, |ψ x| ≤ 1 + |θ| := fun x => (abs_sub _ _).trans (by linarith [hτB x])
  have hAdmAnchor := AteApplicationComponents.anchor_binary_admissible μX Phat phat hp c lX uX r
    hc hOverlap hMarginal
  have hAnchor : (Phat,Qhat) ∈ model := hAdmAnchor.1
  have hMarg := GeneralUpperBiasComponents.marginal_represents ν (Measure.count : Measure Bool)
    Phat phat hp
  have hkEq : marginalDensity (Measure.count : Measure Bool) phat = k := by
    rw [AteApplicationComponents.binary_marginal_density]
    rfl
  have hq : RepresentsDensity ν Qhat k := by
    rw [← hkEq]
    exact hMarg
  have hkAE : k =ᵐ[ν] q Qhat :=
    (ApplicationDensityComponents.application_density_ae ν (fun _ => True) Qhat k hq).symm
  have hkMeas : Measurable k := hq.1
  -- the direction
  let d : RawDirection (X × Bool) Bool := (fun o => ψ o.1.1 * phat o,fun z => ψ z.1 * k z)
  have hdG : Measurable d.1 := (hψ.comp (measurable_fst.comp measurable_fst)).mul hp.1
  have hdK : Measurable d.2 := (hψ.comp measurable_fst).mul hkMeas
  let Cb := (1 + |θ|) * (2*uX)
  have hθ0 : 0 ≤ 1 + |θ| := by positivity
  have hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ Cb := by
    refine ae_of_all _ fun o => ?_
    change |ψ o.1.1 * phat o| ≤ Cb
    rw [abs_mul]
    have hb := hCells o.1.1 o.1.2 o.2
    have hpo : |phat o| ≤ 2*uX := by
      rw [abs_of_nonneg (hl.le.trans hb.1)]
      linarith [hb.2]
    exact mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hθ0
  have hDK : ∀ᵐ z ∂ν, |d.2 z| ≤ Cb := by
    refine ae_of_all _ fun z => ?_
    change |ψ z.1 * (phat (z,false) + phat (z,true))| ≤ Cb
    rw [abs_mul]
    have hb0 := hCells z.1 z.2 false
    have hb1 := hCells z.1 z.2 true
    have hkz : |phat (z,false) + phat (z,true)| ≤ 2*uX := by
      rw [abs_of_nonneg (add_nonneg (hl.le.trans hb0.1) (hl.le.trans hb1.1))]
      linarith [hb0.2,hb1.2]
    exact mul_le_mul (hψB z.1) hkz (abs_nonneg _) hθ0
  have hFinite := AteRawDirectionComponents.bounded_direction_finite_gauge μ ν d hdG hdK Cb
    hDG hDK
  have hτI : Integrable (fun o : (X × Bool) × Bool => τ o.1.1)
      (Phat : Measure ((X × Bool) × Bool)) :=
    (integrable_const (1 : ℝ)).mono'
      (hτ.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hτB o.1.1)
  have hψ0 : (∫ o, ψ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool))) = 0 := by
    change (∫ o, (τ o.1.1 - θ) ∂(Phat : Measure ((X × Bool) × Bool))) = 0
    rw [integral_sub hτI (integrable_const θ),integral_const]
    simp [θ]
  have hG0val : (∫ o, d.1 o ∂μ) = 0 := by
    rw [← hψ0]
    exact (GeneralUpperBiasComponents.represented_integral μ Phat phat (fun o => ψ o.1.1) hp).symm
  have hψQ : (∫ z, ψ z.1 ∂(Qhat : Measure (X × Bool))) =
      ∫ o, ψ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool)) :=
    integral_map measurable_fst.aemeasurable (hψ.comp measurable_fst).aestronglyMeasurable
  have hK0val : (∫ z, d.2 z ∂ν) = 0 := by
    rw [← hψ0,← hψQ]
    exact (GeneralUpperBiasComponents.represented_integral ν Qhat k (fun z => ψ z.1) hq).symm
  have hCentered : RawCentered μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) d := by
    constructor
    · rw [withDensityᵥ_apply hFinite.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hG0val
    · rw [withDensityᵥ_apply hFinite.2.2.2.1 MeasurableSet.univ,Measure.restrict_univ]
      exact hK0val
  have hProj : ((binaryReference μX).withDensityᵥ d.1).map Prod.fst = ν.withDensityᵥ d.2 :=
    AteRawDirectionComponents.binary_marginal_of_fiber_sums μX d hFinite.2.1 (fun x b => by
      change ψ x * phat ((x,b),false) + ψ x * phat ((x,b),true) =
        ψ x * (phat ((x,b),false) + phat ((x,b),true))
      ring)
  have hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ uX :=
    ae_of_all _ fun o => hCells o.1.1 o.1.2 o.2
  have hqLower : ∀ᵐ z ∂ν, l ≤ k z := ae_of_all _ fun z => by
    change l ≤ phat (z,false) + phat (z,true)
    linarith [(hCells z.1 z.2 false).1,(hCells z.1 z.2 true).1]
  have hJoint := (AteDirectionFeasibilityComponents.bounded_binary_joint_perturbation_and_modulation
    μX Phat Qhat phat k hp hq rfl l uX r Cb hl hr (by positivity) hpBox hqLower hAnchor d hFinite
    hCentered hProj hDG hDK).1
  have hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity μ P (p P) ∧ RepresentsDensity ν Q (q Q) := by
    intro P Q hPQ
    have hAd := AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l uX P Q hPQ
    exact ⟨hAd.2.1,hAd.2.2.1⟩
  -- the first-order change of the target
  have hκ : (∫ z, τ z.1 * (ψ z.1 * k z) ∂ν) ≠ 0 := by
    have hstep1 : (∫ z, τ z.1 * (ψ z.1 * k z) ∂ν) =
        ∫ z, τ z.1 * ψ z.1 ∂(Qhat : Measure (X × Bool)) := by
      rw [GeneralUpperBiasComponents.represented_integral ν Qhat k (fun z => τ z.1 * ψ z.1) hq]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    have hstep2 : (∫ z, τ z.1 * ψ z.1 ∂(Qhat : Measure (X × Bool))) =
        ∫ o, τ o.1.1 * ψ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool)) :=
      integral_map measurable_fst.aemeasurable
        ((hτ.mul hψ).comp measurable_fst).aestronglyMeasurable
    have hψI : Integrable (fun o : (X × Bool) × Bool => ψ o.1.1)
        (Phat : Measure ((X × Bool) × Bool)) := hτI.sub (integrable_const θ)
    have hsqI : Integrable (fun o : (X × Bool) × Bool => ψ o.1.1 ^ 2)
        (Phat : Measure ((X × Bool) × Bool)) :=
      (integrable_const ((1 + |θ|)^2)).mono'
        ((hψ.comp (measurable_fst.comp measurable_fst)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun o => by
          rw [Real.norm_eq_abs,abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψB o.1.1) 2)
    have hstep3 : (∫ o, τ o.1.1 * ψ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool))) =
        ∫ o, ψ o.1.1 ^ 2 ∂(Phat : Measure ((X × Bool) × Bool)) := by
      have hfun : (fun o : (X × Bool) × Bool => τ o.1.1 * ψ o.1.1) =
          (fun o => ψ o.1.1 ^ 2 + θ * ψ o.1.1) := by
        funext o
        change τ o.1.1 * (τ o.1.1 - θ) = (τ o.1.1 - θ)^2 + θ * (τ o.1.1 - θ)
        ring
      rw [hfun,integral_add hsqI (hψI.const_mul θ),integral_const_mul,hψ0,mul_zero,add_zero]
    rw [hstep1,hstep2,hstep3]
    intro hzero
    apply hNonconst
    refine ⟨θ,?_⟩
    have hsqμ : (∫ o, ψ o.1.1 ^ 2 * phat o ∂μ) = 0 := by
      rw [← hzero]
      exact (GeneralUpperBiasComponents.represented_integral μ Phat phat
        (fun o => ψ o.1.1 ^ 2) hp).symm
    have hsqμI : Integrable (fun o => ψ o.1.1 ^ 2 * phat o) μ :=
      (GeneralUpperBiasComponents.represented_integrable_iff μ Phat phat
        (fun o => ψ o.1.1 ^ 2) hp).mp hsqI
    have hnn : 0 ≤ᵐ[μ] fun o => ψ o.1.1 ^ 2 * phat o :=
      ae_of_all _ fun o => mul_nonneg (sq_nonneg _)
        (hl.le.trans (hCells o.1.1 o.1.2 o.2).1)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsqμI).mp hsqμ
    have hae' : ∀ᵐ o ∂μ, τ o.1.1 = θ := by
      filter_upwards [hae] with o ho
      have hpo : phat o ≠ 0 := (hl.trans_le (hCells o.1.1 o.1.2 o.2).1).ne'
      have hsq : ψ o.1.1 ^ 2 = 0 := by
        rcases mul_eq_zero.mp ho with h | h
        · exact h
        · exact absurd h hpo
      have hψo : τ o.1.1 - θ = 0 := by simpa using hsq
      linarith
    have h1 : ∀ᵐ z ∂ν, τ z.1 = θ :=
      (Measure.ae_ae_of_ae_prod hae').mono fun z hz => (Measure.ae_count_iff.mp hz) true
    exact (Measure.ae_ae_of_ae_prod h1).mono fun x hx => (Measure.ae_count_iff.mp hx) true
  have hResult := ReweightingDirection.preserving_direction_of_reweighting
    μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) p q model Phat Qhat
    (ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (ReferenceDirectionNormComponents.referenceDensityGauge ν)
    binaryGammaSlice binaryAlphaSlice
    (Definitions.CsTargetFunctional armContrastMap
      (fun P => Definitions.selectedGamma binaryGammaSlice (p P)))
    ψ k (fun z => τ z.1) (1 + |θ|) 1 hψ hψB
    (by rw [hSelf]; exact hFinite)
    (by rw [hSelf]; exact hJoint)
    hkAE hAnchor hModelRep
    (by
      intro s _hsm hs P Q _hPQ hpP _hqQ
      rw [hSelf] at hpP ⊢
      exact binary_scale_invariance μX phat (p P) (q Qhat) (q Q) s hs hpP)
    (by
      intro P Q hPQ hγ
      rw [hSelf] at hγ
      have hQac : (Q : Measure (X × Bool)) ≪ ν := by
        rw [← (hModelRep P Q hPQ).2.2.2]
        exact withDensity_absolutelyContinuous _ _
      exact binary_contrast_integral μX phat _ Q hQac hγ)
    (hτ.comp measurable_fst) (fun z => hτB z.1) hκ
  exact hResult

set_option maxHeartbeats 1600000 in
/-- Under [the ATE anchor conditions](hyp:hp,hc,hOverlap,hMarginal,hr,hNondeg,hξ), if [the
anchor's conditional effect is not almost everywhere constant](hyp:hNonconst), [the ATE lower
rate holds for all vanishing radius sequences](goal), with no lower floor on the radii. -/
theorem concrete_binary_lower_rate_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX r ξ : ℝ) (hc : Assumptions.AteConstant c)
    (hOverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hMarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hr : 0 < r)
    (hNondeg : Assumptions.AteSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, binaryArmContrast phat x = a) :
    let l := lX*c^2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
    ConcreteLowerRateAllRadii χ γ α model Phat (trainingMarginal Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let l := lX*c^2
  let M := binarySliceClass l uX
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l uX)
  let coupling := fun P Q => (P,Q) ∈ model
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  obtain ⟨hFrame,hFloorRate⟩ :=
    AteConcreteApplicationComponents.concrete_binary_application_and_lower_rate μX Phat phat hp
      c lX uX r ξ 1 hc hOverlap hMarginal hr hNondeg hξ one_pos
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l uX PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M p q coupling = model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) M model p q hAll
  obtain ⟨_normG,_normK,_domain,_Φ,_rReg,_ct,_L₁,_L₂,_Lχ₂,_Lχ₃,_d₀,_d₁,_e₀,_e₁,_dc,
    _hG,_hK,_hModG,_hModK,hAnchor,hConv,hOwner,_⟩ := hFrame
  have hDensity := AteApplicationComponents.anchor_binary_density_bounded μX Phat phat hp c lX uX
    hc hOverlap hMarginal
  have hDir := binary_reweighting_direction μX Phat phat hp c lX uX r hc hOverlap hMarginal hr
    hNonconst
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := (Measure.count : Measure Bool)) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (valueγ := binaryGammaSlice) (valueα := binaryAlphaSlice) (ξ := ξ) (χ := χ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ)
    (h_normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν)
    (h_convex := hConv) (h_density := hDensity)
    (h_parametric := by simpa only [hModelEq] using hDir)
    (h_quantile := hξ)
    (h_meas := by
      intro P Q hPQ
      rw [hModelEq] at hPQ
      exact hOwner.selected_measurable P Q (hAll (P,Q) hPQ))
  simp only [hModelEq] at hRoot
  exact ConcreteFloorFree.all_radii_of_floor_and_root χ γ α model Phat Qhat ξ 1
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ one_pos hFloorRate hRoot

/-- [On the literal compact-uniform covariate support, at the radius of the ATE example, the
ATE lower rate holds for all vanishing radius sequences](goal) when [the anchor's conditional
effect is not almost everywhere constant](hyp:hNonconst), under [the conditions of the ATE
example](hyp:hp,hc,hoverlap,hmarginal,hnondeg,hξ).  The anchor covariate density is bounded
above and below, so "almost everywhere" under the reference and under the anchor covariate law
coincide. -/
theorem SourceAtePinnedAllRadii (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : CompactUniformReferenceComponents.SourceAteSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, binaryArmContrast phat x = a) :
    let l := lX * c ^ 2
    let u := uX
    let r := l / 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    ConcreteLowerRateAllRadii χ γ α model Phat (trainingMarginal Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hr : 0 < (lX*c^2)/2 :=
    half_pos (mul_pos hmarginal.1 (sq_pos_of_pos hc.1))
  exact concrete_binary_lower_rate_all_radii μX Phat phat hp c lX uX ((lX*c^2)/2) ξ hc hoverlap
    hmarginal hr (CompactUniformReferenceComponents.ate_source_to_generic S μX hnondeg) hξ
    hNonconst

end Papers.GeneralFunctional.AteFloorFree
