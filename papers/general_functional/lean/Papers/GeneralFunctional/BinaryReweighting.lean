module

public import Papers.GeneralFunctional.AteFloorFree

/-!
# Covariate-reweighting directions in binary treatment-response models

For a raw anchor density of covariates, binary treatment and binary response that lies between
two positive constants, and a bounded function `τ` of the covariate that is not almost everywhere
constant, the direction that multiplies the anchor density by `τ` minus its anchor mean is a
nuisance-preserving parametric direction for every target that equals the mean of `τ` under the
target law whenever the regression nuisance equals the anchor's.  The ATE and log-odds examples
are instances.
Source: `sections/main/examples.tex`, last sentences of Theorems `thm:ate` and `thm:lod`.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.BinaryReweighting
open AEParametricRatePreserving

variable {X : Type*} [MeasurableSpace X]

/-- If [a function equals a second function almost everywhere under the reference](hyp:hγ) and
[the target law is dominated by the reference](hyp:hQ), then [the arm-contrast moment of the
first under the target law is the expectation of the arm contrast of the second](goal). -/
lemma contrast_integral_of_ae (μX : Measure X) [SFinite μX]
    (G γP : X × Bool → ℝ) (Q : ProbabilityMeasure (X × Bool))
    (hQ : (Q : Measure (X × Bool)) ≪ μX.prod (Measure.count : Measure Bool))
    (hγ : γP =ᵐ[μX.prod (Measure.count : Measure Bool)] G) :
    (∫ z, armContrastMap z γP ∂(Q : Measure (X × Bool))) =
      ∫ z, (G (z.1,true) - G (z.1,false)) ∂(Q : Measure (X × Bool)) := by
  have hγ' : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), γP z = G z := hγ
  have h2 : ∀ᵐ x ∂μX, ∀ d, γP (x,d) = G (x,d) :=
    (Measure.ae_ae_of_ae_prod hγ').mono fun x hx => Measure.ae_count_iff.mp hx
  have h3 : ∀ᵐ z ∂μX.prod (Measure.count : Measure Bool), ∀ d, γP (z.1,d) = G (z.1,d) :=
    (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := (Measure.count : Measure Bool))).ae h2
  apply integral_congr_ae
  filter_upwards [hQ.ae_le h3] with z hz
  change γP (z.1,true) - γP (z.1,false) = _
  rw [hz true,hz false]

set_option maxHeartbeats 1600000 in
/-- For [an anchor law with raw density between two positive constants](hyp:hp,hl,hu,hCellsO)
[in the local binary model](hyp:hr,hAnchor), [a measurable bounded function of the covariate that
is not almost everywhere constant](hyp:hτ,hτB,hNonconst), [a regression slice map whose selected
nuisance is unchanged when the density is multiplied by a positive function of the
covariate](hyp:hScale), and [a target equal to the target-law mean of that function whenever the
regression nuisance equals the anchor's](hyp:hTarget), [the model has a nuisance-preserving
parametric direction](goal): the covariate-reweighting direction whose multiplier is the function
minus its anchor mean. -/
lemma binary_reweighting_direction_of_cells
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (l u r : ℝ) (hl : 0 < l) (hu : 0 < u) (hr : 0 < r)
    (hCellsO : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hAnchor : (Phat,trainingMarginal Phat) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u))
    (valueγ : X → (Bool × Bool → ℝ) → Bool → ℝ)
    (χ : ProbabilityMeasure ((X × Bool) × Bool) → ProbabilityMeasure (X × Bool) → ℝ)
    (τ : X → ℝ) (CF : ℝ) (hτ : Measurable τ) (hτB : ∀ x, |τ x| ≤ CF)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, τ x = a)
    (hScale : ∀ s : X → ℝ, (∀ x, 0 < s x) → ∀ pP : (X × Bool) × Bool → ℝ,
      pP =ᵐ[(μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)]
        (fun o => s o.1.1 * phat o) →
      Definitions.selectedGamma valueγ pP =ᵐ[μX.prod (Measure.count : Measure Bool)]
        Definitions.selectedGamma valueγ phat)
    (hTarget : ∀ P Q, (P,Q) ∈ noShiftLocalModel (binaryLocalLaws μX phat r l u) →
      Definitions.selectedGamma valueγ (binaryPresentation μX Phat phat P)
        =ᵐ[μX.prod (Measure.count : Measure Bool)] Definitions.selectedGamma valueγ phat →
      χ P Q = ∫ z, τ z.1 ∂(Q : Measure (X × Bool))) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    NuisancePreservingParametricDirection μX (Measure.count : Measure Bool)
      (Measure.count : Measure Bool) p q Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge
        (μX.prod (Measure.count : Measure Bool)))
      valueγ binaryAlphaSlice χ model := by
  classical
  dsimp only
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity ν (fun _ => True)
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let θ := ∫ o, τ o.1.1 ∂(Phat : Measure ((X × Bool) × Bool))
  let ψ : X → ℝ := fun x => τ x - θ
  let k : X × Bool → ℝ := fun z => phat (z,false) + phat (z,true)
  have hCells : ∀ (x : X) (d y : Bool), l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u :=
    fun x d y => hCellsO ((x,d),y)
  have hSelf : p Phat = phat := by simp [p,binaryPresentation,anchoredApplicationDensity]
  have hτB1 : ∀ x, |τ x| ≤ 1 + |CF| := fun x => (hτB x).trans (by linarith [le_abs_self CF])
  have hψ : Measurable ψ := hτ.sub measurable_const
  have hψB : ∀ x, |ψ x| ≤ 1 + |CF| + |θ| := fun x => (abs_sub _ _).trans (by linarith [hτB1 x])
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
  let Cb := (1 + |CF| + |θ|) * (2*u)
  have hθ0 : 0 ≤ 1 + |CF| + |θ| := by positivity
  have hDG : ∀ᵐ o ∂binaryReference μX, |d.1 o| ≤ Cb := by
    refine ae_of_all _ fun o => ?_
    change |ψ o.1.1 * phat o| ≤ Cb
    rw [abs_mul]
    have hb := hCells o.1.1 o.1.2 o.2
    have hpo : |phat o| ≤ 2*u := by
      rw [abs_of_nonneg (hl.le.trans hb.1)]
      linarith [hb.2]
    exact mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hθ0
  have hDK : ∀ᵐ z ∂ν, |d.2 z| ≤ Cb := by
    refine ae_of_all _ fun z => ?_
    change |ψ z.1 * (phat (z,false) + phat (z,true))| ≤ Cb
    rw [abs_mul]
    have hb0 := hCells z.1 z.2 false
    have hb1 := hCells z.1 z.2 true
    have hkz : |phat (z,false) + phat (z,true)| ≤ 2*u := by
      rw [abs_of_nonneg (add_nonneg (hl.le.trans hb0.1) (hl.le.trans hb1.1))]
      linarith [hb0.2,hb1.2]
    exact mul_le_mul (hψB z.1) hkz (abs_nonneg _) hθ0
  have hFinite := AteRawDirectionComponents.bounded_direction_finite_gauge μ ν d hdG hdK Cb
    hDG hDK
  have hτI : Integrable (fun o : (X × Bool) × Bool => τ o.1.1)
      (Phat : Measure ((X × Bool) × Bool)) :=
    (integrable_const (1 + |CF|)).mono'
      (hτ.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hτB1 o.1.1)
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
  have hpBox : ∀ᵐ o ∂binaryReference μX, l ≤ phat o ∧ phat o ≤ u :=
    ae_of_all _ fun o => hCells o.1.1 o.1.2 o.2
  have hqLower : ∀ᵐ z ∂ν, l ≤ k z := ae_of_all _ fun z => by
    change l ≤ phat (z,false) + phat (z,true)
    linarith [(hCells z.1 z.2 false).1,(hCells z.1 z.2 true).1]
  have hJoint := (AteDirectionFeasibilityComponents.bounded_binary_joint_perturbation_and_modulation
    μX Phat Qhat phat k hp hq rfl l u r Cb hl hr (by positivity) hpBox hqLower hAnchor d hFinite
    hCentered hProj hDG hDK).1
  have hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity μ P (p P) ∧ RepresentsDensity ν Q (q Q) := by
    intro P Q hPQ
    have hAd := AteApplicationComponents.binary_candidate_admissible μX Phat phat hp r l u P Q hPQ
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
      (integrable_const ((1 + |CF| + |θ|)^2)).mono'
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
    valueγ binaryAlphaSlice χ
    ψ k (fun z => τ z.1) (1 + |CF| + |θ|) CF hψ hψB
    (by rw [hSelf]; exact hFinite)
    (by rw [hSelf]; exact hJoint)
    hkAE hAnchor hModelRep
    (by
      intro s _hsm hs P Q _hPQ hpP _hqQ
      rw [hSelf] at hpP ⊢
      exact ⟨hScale s hs (p P) hpP,
        (AteFloorFree.binary_scale_invariance μX phat (p P) (q Qhat) (q Q) s hs hpP).2⟩)
    (by
      intro P Q hPQ hγ
      rw [hSelf] at hγ
      exact hTarget P Q hPQ hγ)
    (hτ.comp measurable_fst) (fun z => hτB z.1) hκ
  exact hResult


end Papers.GeneralFunctional.BinaryReweighting
