module

public import Papers.GeneralFunctional.FiberReweighting
public import Papers.GeneralFunctional.ApeBoundedApplicationComponents
public import Papers.GeneralFunctional.ExampleWitnessComponents
public import Papers.GeneralFunctional.Helpers.ParametricRatePreservingStrict
public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree

/-!
# The average-policy-effect example without the lower floor on the radii

If the anchor's conditional policy effect `x ↦ E[g(X,τ(D)) - g(X,D) | X = x]` is not almost
everywhere constant, the lower rate of the average-policy-effect example holds for all vanishing
radius sequences.
Source: `sections/main/examples.tex`, Theorem `thm:ape`, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ApeFloorFree
open AEParametricRatePreserving ConditionalMeanMultiplier
open ApeBoundedApplication.Policy ApeBoundedApplication.PopulationTransport
  ApeBoundedApplication.Riesz ApeBoundedApplication.Target
  ApeBoundedApplication.BoundedPresentation ApeBoundedApplication.Rate

variable {X : Type*} [MeasurableSpace X]

/-- For [a policy](hyp:τ), [a raw density of covariates, dose and binary response](hyp:p) and
[a covariate](hyp:x), [the conditional policy effect is the conditional mean, given the
covariate, of the regression at the policy dose minus the regression at the observed
dose](goal). -/
noncomputable def conditionalPolicyEffect (τ : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ) (x : X) : ℝ :=
  condMean intervalReference (fun z : X × ℝ => continuousMass p z.1 z.2)
    (fun z => apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice p)) x

set_option maxHeartbeats 1600000 in
-- the proof assembles the hypotheses of the generic reweighting lemma in one context
/-- Under [the average-policy-effect anchor conditions](hyp:hp,hb,hr,hτ), if [the anchor's
conditional policy effect is not almost everywhere constant](hyp:hNonconst), [the
average-policy-effect model has a nuisance-preserving parametric direction](goal). -/
lemma ape_reweighting_direction
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalPolicyEffect τ phat x = c) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional (apeLinearMap τ) γ
    let model := noShiftLocalModel
      (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
    NuisancePreservingParametricDirection μX intervalReference (Measure.count : Measure Bool)
      p q Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod intervalReference).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))
      continuousGammaSlice (apeAlphaSlice τ) χ model := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  dsimp only
  let ν := μX.prod intervalReference
  let μ := (μX.prod intervalReference).prod (Measure.count : Measure Bool)
  let p0 := clipDensity l u phat
  let g0 := Definitions.selectedGamma continuousGammaSlice p0
  let F0 : X × ℝ → ℝ := fun z => g0 (z.1,intervalPolicy τ z.2) - g0 z
  let model := noShiftLocalModel
    (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u))
  have hSelf : presentation μX Phat phat l u Phat = p0 := presentation_anchor μX Phat phat l u
  have hμ₂ : intervalReference ≠ 0 := by
    intro h0
    have h1 : intervalReference Set.univ = 0 := by rw [h0]; rfl
    simp [intervalReference,Real.volume_Icc] at h1
  have hp0M : Measurable p0 := clip_measurable l u phat hp.1
  have hp0B : ∀ o, l ≤ p0 o ∧ p0 o ≤ u := clip_bounds l u phat hb.2.1
  have hLaw := anchor_in_original_laws μX Phat phat hp l u r hb
  have hAnchor : (Phat,trainingMarginal Phat) ∈ model := ⟨hLaw,rfl⟩
  have hAdAll := presentation_admissible μX Phat phat hp l u r hb
  have hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity μ P (presentation μX Phat phat l u P) ∧
      RepresentsDensity ν Q (applicationDensity ν (fun _ => True) Q) := by
    intro P Q hPQ
    have hAd := hAdAll (P,Q) hPQ
    exact ⟨hAd.2.1,hAd.2.2.1⟩
  have hcell : ∀ y, Measurable fun z : X × ℝ => p0 (z,y) := fun y =>
    hp0M.comp (measurable_id.prodMk measurable_const)
  have hg0M : Measurable g0 := (hcell true).div ((hcell false).add (hcell true))
  have hg0B : ∀ z, |g0 z| ≤ 1 := by
    intro z
    have h1 := (hp0B (z,true)).1
    have h0 := (hp0B (z,false)).1
    have hpos : 0 < p0 (z,false) + p0 (z,true) := by linarith [hb.1]
    change |p0 (z,true) / (p0 (z,false) + p0 (z,true))| ≤ 1
    rw [abs_div,abs_of_pos hpos,div_le_one hpos,abs_of_nonneg (hb.1.le.trans h1)]
    linarith [hb.1]
  have hF0M : Measurable F0 :=
    (hg0M.comp (measurable_fst.prodMk ((intervalPolicy_measurable hτ).comp measurable_snd))).sub
      hg0M
  have hF0B : ∀ z, |F0 z| ≤ 2 := fun z =>
    (abs_sub _ _).trans (by linarith [hg0B (z.1,intervalPolicy τ z.2),hg0B z])
  have hIcc : ∀ᵐ z ∂ν, z.2 ∈ Set.Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae
      (ae_restrict_mem measurableSet_Icc)
  -- the conditional mean computed from the clipped anchor density equals the stated one
  have hNonconst' : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX,
      condMean intervalReference (fun z : X × ℝ => p0 (z,false) + p0 (z,true)) F0 x = c := by
    rintro ⟨c,hc⟩
    apply hNonconst
    refine ⟨c,?_⟩
    have hClip : p0 =ᵐ[μ] phat := clip_ae _ l u phat hb.2.2
    have hz0 : ∀ᵐ z ∂ν, ∀ y, p0 (z,y) = phat (z,y) :=
      (Measure.ae_ae_of_ae_prod hClip).mono fun z hz => Measure.ae_count_iff.mp hz
    have hzτ : ∀ᵐ z ∂ν, ∀ y, p0 ((z.1,τ z.2),y) = phat ((z.1,τ z.2),y) := policy_ae μX hτ hz0
    have hAll : ∀ᵐ z ∂ν, (p0 (z,false) + p0 (z,true) = continuousMass phat z.1 z.2) ∧
        F0 z = apeLinearMap τ z (Definitions.selectedGamma continuousGammaSlice phat) := by
      filter_upwards [hz0,hzτ,hIcc] with z ha hbτ hcI
      constructor
      · change p0 (z,false) + p0 (z,true) = phat (z,false) + phat (z,true)
        rw [ha false,ha true]
      · change p0 ((z.1,intervalPolicy τ z.2),true) /
            (p0 ((z.1,intervalPolicy τ z.2),false) + p0 ((z.1,intervalPolicy τ z.2),true)) -
            p0 (z,true) / (p0 (z,false) + p0 (z,true)) =
          phat ((z.1,τ z.2),true) / (phat ((z.1,τ z.2),false) + phat ((z.1,τ z.2),true)) -
            phat (z,true) / (phat (z,false) + phat (z,true))
        rw [intervalPolicy_eq hcI,hbτ true,hbτ false,ha true,ha false]
    have hx := Measure.ae_ae_of_ae_prod hAll
    filter_upwards [hc,hx] with x hcx hxd
    rw [← hcx]
    unfold conditionalPolicyEffect condMean
    congr 1
    · apply integral_congr_ae
      filter_upwards [hxd] with d hd
      change apeLinearMap τ (x,d) (Definitions.selectedGamma continuousGammaSlice phat) *
        continuousMass phat x d = F0 (x,d) * (p0 ((x,d),false) + p0 ((x,d),true))
      rw [hd.1,hd.2]
    · apply integral_congr_ae
      filter_upwards [hxd] with d hd
      change continuousMass phat x d = p0 ((x,d),false) + p0 ((x,d),true)
      rw [hd.1]
  have hqk := continuous_mass_represents μX Phat phat hp
  have hu : 0 < u := hb.1.trans_le hb.2.1
  refine FiberReweighting.reweighting_direction_of_bounded_anchor μX intervalReference hμ₂
    (presentation μX Phat phat l u) model Phat p0 l u hb.1 hu
    (clip_represents _ Phat phat hp l u hb.2.2) (Filter.EventuallyEq.of_eq hSelf.symm)
    hp0B hAnchor hModelRep continuousGammaSlice (apeAlphaSlice τ) _
    F0 2 hF0M hF0B hNonconst' ?_ ?_ ?_
  · intro ψ B _hψM hB hψB
    dsimp only
    intro hd hMarg hCenter
    have hB0 : 0 < B * (2*u) := by positivity
    refine ApeBoundedApplication.PairCentering.clipped_centered_joint_perturbation μX Phat phat _
      hp hqk l u r (B * (2*u)) hb hr hB0 _ hd hMarg hCenter ?_ ?_
    · intro o
      change |ψ o.1.1 * p0 o| ≤ B * (2*u)
      rw [abs_mul]
      have hpo : |p0 o| ≤ 2*u := by
        rw [abs_of_nonneg (hb.1.le.trans (hp0B o).1)]
        linarith [(hp0B o).2]
      exact mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hB.le
    · intro z
      change |ψ z.1 * (p0 (z,false) + p0 (z,true))| ≤ B * (2*u)
      rw [abs_mul]
      have hkz : |p0 (z,false) + p0 (z,true)| ≤ 2*u := by
        rw [abs_of_nonneg (by linarith [(hp0B (z,false)).1,(hp0B (z,true)).1,hb.1])]
        linarith [(hp0B (z,false)).2,(hp0B (z,true)).2]
      exact mul_le_mul (hψB z.1) hkz (abs_nonneg _) hB.le
  · intro s _hsm hs P Q _hPQ hpP _hqQ
    rw [hSelf] at hpP ⊢
    have hz : ∀ᵐ z ∂ν, ∀ y, presentation μX Phat phat l u P (z,y) = s z.1 * p0 (z,y) :=
      (Measure.ae_ae_of_ae_prod hpP).mono fun z hz => Measure.ae_count_iff.mp hz
    have hi := (joint_quasiMeasurePreserving μX hτ).2.ae hz
    constructor
    · filter_upwards [hz] with z hz
      change presentation μX Phat phat l u P (z,true) /
          (presentation μX Phat phat l u P (z,false) + presentation μX Phat phat l u P (z,true)) =
        p0 (z,true) / (p0 (z,false) + p0 (z,true))
      rw [hz true,hz false,← mul_add,mul_div_mul_left _ _ (hs z.1).ne']
    · filter_upwards [hz,hi] with z hz hi
      rw [alpha_formula,alpha_formula]
      dsimp only [continuousMass]
      rw [hz false,hz true,hi false,hi true]
      have key : ∀ c a1 a2 D b1 b2 : ℝ, c ≠ 0 →
          (c*a1 + c*a2) / D / (c*b1 + c*b2) - 1 = (a1 + a2) / D / (b1 + b2) - 1 := by
        intro c a1 a2 D b1 b2 hc
        rw [← mul_add,← mul_add,mul_div_assoc,mul_div_mul_left _ _ hc]
      exact key (s z.1) _ _ _ _ _ (hs z.1).ne'
  · intro P Q hPQ hγ
    rw [hSelf] at hγ
    have hQac : (Q : Measure (X × ℝ)) ≪ ν := by
      rw [← (hModelRep P Q hPQ).2.2.2]
      exact withDensity_absolutelyContinuous _ _
    have h1 := linear_map_congr_ae μX hτ _ _ hγ
    change (∫ z, apeLinearMap τ z
      (Definitions.selectedGamma continuousGammaSlice (presentation μX Phat phat l u P))
        ∂(Q : Measure (X × ℝ))) = ∫ z, F0 z ∂(Q : Measure (X × ℝ))
    apply integral_congr_ae
    filter_upwards [hQac.ae_le h1,hQac.ae_le hIcc] with z h1z hzI
    rw [h1z]
    change g0 (z.1,τ z.2) - g0 z = g0 (z.1,intervalPolicy τ z.2) - g0 z
    rw [intervalPolicy_eq hzI]

set_option maxHeartbeats 1600000 in
-- the proof unpacks the application framework and calls the root-`n` theorem
/-- Under [the average-policy-effect conditions](hyp:hp,hb,hr,hτ,hNot,hNonzero,hNondeg,h_bk7,hξ),
if [the anchor's conditional policy effect is not almost everywhere constant](hyp:hNonconst),
[the lower rate for the integral form of the target, with the bounded density selector, holds
for all vanishing radius sequences](goal). -/
lemma integral_lower_rate_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hNondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (h_bk7 : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat) Phat
      (l/2) l u)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalPolicyEffect τ phat x = c) :
    let p := presentation μX Phat phat l u
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := Definitions.CsTargetFunctional (apeLinearMap τ) γ
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel
        (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  dsimp only
  let M := continuousSliceClass l u
  let ν := μX.prod intervalReference
  let μ := continuousReference μX
  let Qhat := trainingMarginal Phat
  let p := presentation μX Phat phat l u
  let q := applicationDensity ν (fun _ => True)
  let model := noShiftLocalModel (applicationLawClass μ (fun _ => True) phat r (l/2) (2*u))
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha (apeAlphaSlice τ) (p R) (q S)
  let χ := Definitions.CsTargetFunctional (apeLinearMap τ) γ
  have hFloorRate := integral_lower_rate μX Phat phat hp l u r hb hr hτ hNot hNonzero hNondeg
    h_bk7 ξ 1 hξ one_pos
  have hFrame := integral_framework μX Phat phat hp l u r hb hr hτ hNot hNonzero 0
  have hAdAll := presentation_admissible μX Phat phat hp l u r hb
  have hModelEq : feasibleModel μX intervalReference (Measure.count : Measure Bool) M p q
      coupling = model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference
      (Measure.count : Measure Bool) M model p q hAdAll
  obtain ⟨_normG,_normK,_domain,_Φ,_rReg,_ct,_L1,_L2,_Lchi2,_Lchi3,_d0,_d1,_e0,_e1,_dc,
    _hNG,_hNK,_hModG,_hModK,hBase,hConv,hOwner,_⟩ := hFrame
  let old := anchoredApplicationDensity μ (fun _ => True) Phat phat
  have hOldAnchor : old Phat = phat := by simp [old,anchoredApplicationDensity]
  have hOldRep : RepresentsDensity μ Phat (old Phat) := by rw [hOldAnchor]; exact hp
  have hOldDist : densityDistance μ (old Phat) (old Phat) ≤ ENNReal.ofReal (l/2) := by
    change eLpNorm (fun o => old Phat o - old Phat o) ⊤ μ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : ((X × ℝ) × Bool) → ℝ) ⊤ μ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  have hQB := h_bk7.2 Phat hOldDist
  have hMarg := continuous_mass_represents μX Phat (old Phat) hOldRep
  have hQAE : q Qhat =ᵐ[ν] (fun z => continuousMass (old Phat) z.1 z.2) :=
    (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hBase.2.2.1).symm.trans
      (ApplicationDensityComponents.density_rn_toReal_ae ν Qhat _ hMarg)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨l/2,4*u,hBase.2.1,hBase.2.2.1,half_pos hb.1,(by linarith [hb.1,hb.2.1]),?_,?_⟩
    · exact (ae_of_all _ (presentation_bounds μX Phat phat l u hb.1 hb.2.1 Phat)).mono fun o ho =>
        ⟨ho.1,by linarith [ho.2,hb.1,hb.2.1]⟩
    · filter_upwards [hQAE,hQB] with z hz hzb
      rw [hz]
      exact ⟨by linarith [hzb.1,hb.1],by linarith [hzb.2,hb.2.1,hb.1]⟩
  have hDir := ape_reweighting_direction μX Phat phat hp l u r hb hr hτ hNonconst
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := intervalReference) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod intervalReference).prod (Measure.count : Measure Bool)))
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (valueγ := continuousGammaSlice) (valueα := apeAlphaSlice τ) (ξ := ξ) (χ := χ)
    (h_anchor := by simpa only [hModelEq] using hBase)
    (h_normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm _)
    (h_normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν)
    (h_convex := hConv) (h_density := hDensity)
    (h_parametric := by simpa only [hModelEq] using hDir)
    (h_quantile := hξ)
    (h_meas := by
      intro P Q hPQ
      rw [hModelEq] at hPQ
      exact hOwner.selected_measurable P Q (hAdAll (P,Q) hPQ))
  simp only [hModelEq] at hRoot
  exact ConcreteFloorFree.all_radii_of_floor_and_root χ γ α model Phat Qhat ξ 1
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ one_pos hFloorRate hRoot

set_option maxHeartbeats 1600000 in
-- the proof transfers the rate between targets and between density selectors
/-- Under [the average-policy-effect conditions](hyp:hp,hb,hr,hτ,hNot,hNonzero,hNondeg,h_bk7,hξ),
if [the anchor's conditional policy effect is not almost everywhere constant](hyp:hNonconst),
[the lower rate for the average policy effect, with the original density selector, holds for all
vanishing radius sequences](goal). -/
theorem actual_lower_rate_original_selector_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (l u r : ℝ) (hb : Assumptions.ApeAnchorBounded μX phat l u) (hr : 0 < r)
    {τ : ℝ → ℝ} {lower upper : ℝ} (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hNot : Assumptions.ApePolicyNonidentity τ)
    (hNonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hNondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (h_bk7 : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat) Phat
      (l/2) l u)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalPolicyEffect τ phat x = c) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel
        (applicationLawClass (continuousReference μX) (fun _ => True) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  have hRate := integral_lower_rate_all_radii μX Phat phat hp l u r hb hr hτ hNot hNonzero hNondeg
    h_bk7 ξ hξ hNonconst
  obtain ⟨_,_,_,_,_,_,_,hEq,_⟩ := bounded_model_representations μX Phat phat hp l u r hb hτ
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  obtain ⟨C,hC,hLarge⟩ := ConcreteFloorFree.all_radii_congr_target
    (fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ) _ _ _ _
    Phat (trainingMarginal Phat) ξ hξ' false
    (fun n hn C hsub => AttRateTransportComponents.cs_minimax_congr_on_class _ _ n hn ξ hξ' C
      (fun RS hRS => hEq RS (hsub hRS))) hRate
  refine ⟨C,hC,?_⟩
  intro εγ εα hV
  obtain ⟨N,hN⟩ := hLarge εγ εα hV
  refine ⟨N,?_⟩
  intro n hn hpos
  have h := hN n hn hpos
  have hFit := anchored_fitted_class_eq μX Phat phat hp l u r hb hτ (εγ n) (εα n)
  dsimp only at hFit
  rw [← hFit] at h
  exact h

/-- At the radius of the average-policy-effect example theorem and under its conditions other
than the floor constant, if [the anchor's conditional policy effect is not almost everywhere
constant](hyp:hNonconst), [the lower rate of the example holds for all vanishing radius
sequences](goal). -/
theorem ApePinnedAllRadii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ : ℝ)
    (hbound : Assumptions.ApeAnchorBounded μX phat l u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnotid : Assumptions.ApePolicyNonidentity τ)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalPolicyEffect τ phat x = c) :
    let r := l / 2
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let laws := applicationLawClass (continuousReference μX) (fun _ => True) phat r (l / 2) (2 * u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.ApeTarget μX P τ
    ConcreteLowerRateAllRadii χ γ α model Phat (trainingMarginal Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hr : 0 < l/2 := half_pos hbound.1
  have hBk : Assumptions.Bk7 μX
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      Phat (l/2) l u :=
    ExampleWitnessComponents.bk7_of_anchor_bounds μX Phat phat
      (anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat)
      l u hbound (by simp [anchoredApplicationDensity])
  exact actual_lower_rate_original_selector_all_radii μX Phat phat hp l u (l/2) hbound hr hpolicy
    hnotid hnonzero hnondeg hBk ξ hξ hNonconst

end Papers.GeneralFunctional.ApeFloorFree
