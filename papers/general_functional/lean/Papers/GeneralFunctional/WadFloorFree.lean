module

public import Papers.GeneralFunctional.FiberReweighting
public import Papers.GeneralFunctional.WadC1RateComponents
public import Papers.GeneralFunctional.Helpers.ParametricRatePreservingStrict
public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree
public import Papers.GeneralFunctional.FloorFreeTransport

/-!
# The weighted-average-derivative example without the lower floor on the radii

If the anchor's conditional weighted derivative `x ↦ -∫ ω'(u) g(x,u) du` is not almost everywhere
constant, the lower rates of the weighted-average-derivative example hold for all vanishing
radius sequences.
Source: `sections/main/examples.tex`, Theorem `thm:wad`, last sentence.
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

/-- For [a weight](hyp:ω), [a raw density of covariates, dose and binary response](hyp:p) and
[a covariate](hyp:x), [the conditional weighted derivative is minus the integral over the dose of
the weight derivative times the regression](goal). -/
noncomputable def conditionalWeightedDerivative (ω : ℝ → ℝ) (p : (X × ℝ) × Bool → ℝ) (x : X) : ℝ :=
  wadLinearMap ω (x,(0 : ℝ)) (Definitions.selectedGamma continuousGammaSlice p)

/-- For [a good covariate set](hyp:G), [a raw density](hyp:phat) and [a constant](hyp:l),
[the anchor version equals the raw density at good covariates and doses in the unit interval and
the constant elsewhere](goal). -/
noncomputable def anchorVersion (G : Set X) (phat : (X × ℝ) × Bool → ℝ) (l : ℝ)
    (o : (X × ℝ) × Bool) : ℝ := by
  classical
  exact if o.1.1 ∈ G ∧ o.1.2 ∈ Set.Icc (0 : ℝ) 1 then phat o else l

/-- [The anchor version is measurable](goal) for [a measurable set and density](hyp:hG,hp). -/
lemma anchorVersion_measurable (G : Set X) (hG : MeasurableSet G)
    (phat : (X × ℝ) × Bool → ℝ) (hp : Measurable phat) (l : ℝ) :
    Measurable (anchorVersion G phat l) := by
  classical
  exact Measurable.ite ((hG.preimage measurable_fst.fst).inter
    (measurableSet_Icc.preimage measurable_fst.snd)) hp measurable_const

/-- [The anchor version equals the raw density almost everywhere](goal) when [almost every
covariate is good](hyp:hG). -/
lemma anchorVersion_ae (μX : Measure X) [IsProbabilityMeasure μX] (G : Set X)
    (hG : ∀ᵐ x ∂μX, x ∈ G) (phat : (X × ℝ) × Bool → ℝ) (l : ℝ) :
    anchorVersion G phat l =ᵐ[continuousReference μX] phat := by
  classical
  let : SigmaFinite intervalReference := by unfold intervalReference; infer_instance
  have h1 := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference)
      (ν := (Measure.count : Measure Bool)))).ae hG
  have h2 := ((Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).comp
    (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference)
      (ν := (Measure.count : Measure Bool)))).ae
    (ae_restrict_mem measurableSet_Icc : ∀ᵐ v ∂intervalReference, v ∈ Set.Icc (0 : ℝ) 1)
  filter_upwards [h1,h2] with o ho1 ho2
  have hc : o.1.1 ∈ G ∧ o.1.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨ho1,ho2⟩
  simp only [anchorVersion,if_pos hc]

/-- [The anchor version lies between half the lower bound and twice the upper bound plus the
lower bound](goal) when [the anchor slices at good covariates are in the slice
class](hyp:hl,hAnchor). -/
lemma anchorVersion_bounds (G : Set X) (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ) (hl : 0 < l)
    (hu : 0 < u)
    (hAnchor : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (o : (X × ℝ) × Bool) :
    l/2 ≤ anchorVersion G phat l o ∧ anchorVersion G phat l o ≤ 2*u + l := by
  classical
  by_cases hc : o.1.1 ∈ G ∧ o.1.2 ∈ Set.Icc (0 : ℝ) 1
  · simp only [anchorVersion,if_pos hc]
    have h := (hAnchor o.1.1 hc.1).2 o.1.2 hc.2 o.2
    exact ⟨h.1,by linarith [h.2.1]⟩
  · simp only [anchorVersion,if_neg hc]
    exact ⟨by linarith,by linarith⟩

/-- [The dose sections of the anchor version are continuously differentiable on the unit
interval, bounded, with bounded derivative](goal), for [an anchor with continuously
differentiable dose sections](hyp:hd) whose [slices at good covariates are in the slice
class](hyp:hl,hu,hAnchor). -/
lemma anchorVersion_dose_data (G : Set X) (phat : (X × ℝ) × Bool → ℝ) (l u Cd : ℝ)
    (hl : 0 < l) (hu : 0 < u) (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hAnchor : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd) :
    ∀ x : X, ∀ y : Bool,
      ContDiffOn ℝ 1 (fun v => anchorVersion G phat l ((x,v),y)) (Set.Icc 0 1) ∧
      ∀ v ∈ Set.Icc (0 : ℝ) 1, |anchorVersion G phat l ((x,v),y)| ≤ 2*u + l + Cd ∧
        |derivWithin (fun w => anchorVersion G phat l ((x,w),y)) (Set.Icc 0 1) v| ≤
          2*u + l + Cd := by
  classical
  intro x y
  have hB : ∀ v, |anchorVersion G phat l ((x,v),y)| ≤ 2*u + l + Cd := by
    intro v
    have h := anchorVersion_bounds G phat l u Cd hl hu hAnchor ((x,v),y)
    rw [abs_of_nonneg (by linarith [h.1])]
    linarith [h.2,hd.1]
  by_cases hx : x ∈ G
  · have hEq : ∀ v ∈ Set.Icc (0 : ℝ) 1, anchorVersion G phat l ((x,v),y) = phat ((x,v),y) := by
      intro v hv
      have hc : ((x,v),y).1.1 ∈ G ∧ ((x,v),y).1.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx,hv⟩
      simp only [anchorVersion,if_pos hc]
    refine ⟨(hd.2 x y).1.congr hEq,fun v hv => ⟨hB v,?_⟩⟩
    rw [derivWithin_congr hEq (hEq v hv)]
    exact ((hd.2 x y).2 v hv).trans (by linarith)
  · have hEq : (fun v => anchorVersion G phat l ((x,v),y)) = fun _ => l := by
      funext v
      have hc : ¬ (((x,v),y).1.1 ∈ G ∧ ((x,v),y).1.2 ∈ Set.Icc (0 : ℝ) 1) := fun h => hx h.1
      simp only [anchorVersion,if_neg hc]
    refine ⟨by rw [hEq]; exact contDiffOn_const,fun v hv => ⟨hB v,?_⟩⟩
    rw [hEq]
    have h0 : derivWithin (fun _ : ℝ => l) (Set.Icc (0 : ℝ) 1) v = 0 := by simp
    rw [h0,abs_zero]
    linarith [hd.1]

set_option maxHeartbeats 3200000 in
-- the proof assembles the hypotheses of the generic reweighting lemma in one context
/-- Under [the weighted-average-derivative anchor conditions](hyp:hp,hr,hb,hd,hGM,hG,hAnchorSlice,hω),
if [the anchor's conditional weighted derivative is not almost everywhere
constant](hyp:hNonconst), [the normalized model has a nuisance-preserving parametric
direction](goal). -/
lemma wad_reweighting_direction
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (hAnchorSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ
    NuisancePreservingParametricDirection μX intervalReference (Measure.count : Measure Bool)
      p q Phat (trainingMarginal Phat)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod intervalReference).prod (Measure.count : Measure Bool)))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))
      continuousGammaSlice (wadAlphaSlice ω) χ (normalizedModel μX l u Cd G Phat phat r) := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let : IsFiniteMeasure (continuousReference μX) := by unfold continuousReference; infer_instance
  dsimp only
  let ν := μX.prod intervalReference
  let μ := (μX.prod intervalReference).prod (Measure.count : Measure Bool)
  let lam : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
  let p0 := anchorVersion G phat l
  let g0 := Definitions.selectedGamma continuousGammaSlice p0
  let gphat := Definitions.selectedGamma continuousGammaSlice phat
  let H : X × ℝ → ℝ := fun z => -derivWithin ω (Set.Icc (0 : ℝ) 1) z.2 * g0 z
  let τ0 : X → ℝ := fun x => ∫ u, H (x,u) ∂lam
  let F0 : X × ℝ → ℝ := fun z => τ0 z.1
  let k0 : X × ℝ → ℝ := fun z => p0 (z,false) + p0 (z,true)
  let model := normalizedModel μX l u Cd G Phat phat r
  have hSelf : normalizedSelector μX l u Cd G Phat phat Phat = phat :=
    anchor_exact μX l u Cd G Phat phat
  have hμ₂ : intervalReference ≠ 0 := by
    intro h0
    have h1 : intervalReference Set.univ = 0 := by rw [h0]; rfl
    simp [intervalReference,Real.volume_Icc] at h1
  have hl := hb.1
  have hu := hb.2.1
  have hp0M : Measurable p0 := anchorVersion_measurable G hGM phat hp.1 l
  have hp0B : ∀ o, l/2 ≤ p0 o ∧ p0 o ≤ 2*u + l :=
    anchorVersion_bounds G phat l u Cd hl hu hAnchorSlice
  have hp0ae : p0 =ᵐ[μ] phat := anchorVersion_ae μX G hG phat l
  have hp0Rep : RepresentsDensity μ Phat p0 := by
    refine ⟨hp0M,?_,?_⟩
    · filter_upwards [hp0ae,hp.2.1] with o ho hn
      rw [ho]
      exact hn
    · exact (withDensity_congr_ae (hp0ae.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
  have hAnchor : (Phat,trainingMarginal Phat) ∈ model :=
    anchor_member μX l u Cd G Phat phat hp r hb hd
  have hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity μ P (normalizedSelector μX l u Cd G Phat phat P) ∧
      RepresentsDensity ν Q (applicationDensity ν (fun _ => True) Q) := by
    intro P Q hPQ
    have hAd := candidate_admissible μX l u Cd G Phat phat hp r P Q hPQ
    exact ⟨hAd.2.1,hAd.2.2.1⟩
  have hcell : ∀ y, Measurable fun z : X × ℝ => p0 (z,y) := fun y =>
    hp0M.comp (measurable_id.prodMk measurable_const)
  have hg0M : Measurable g0 := (hcell true).div ((hcell false).add (hcell true))
  have hg0B : ∀ z, |g0 z| ≤ 1 := by
    intro z
    have h1 := (hp0B (z,true)).1
    have h0 := (hp0B (z,false)).1
    have hpos : 0 < p0 (z,false) + p0 (z,true) := by linarith
    change |p0 (z,true) / (p0 (z,false) + p0 (z,true))| ≤ 1
    rw [abs_div,abs_of_pos hpos,div_le_one hpos,abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨Bω,hBω,hdωB⟩ := WadTargetComponents.weight_derivative_bound ω hω
  have hdωM := WadTargetComponents.weight_derivative_measurable ω hω
  have hHM : Measurable H := ((hdωM.comp measurable_snd).neg).mul hg0M
  have hHB : ∀ z, |H z| ≤ Bω := by
    intro z
    change |-derivWithin ω (Set.Icc (0 : ℝ) 1) z.2 * g0 z| ≤ Bω
    rw [abs_mul,abs_neg]
    calc |derivWithin ω (Set.Icc (0 : ℝ) 1) z.2| * |g0 z| ≤ Bω * 1 :=
          mul_le_mul (hdωB z.2) (hg0B z) (abs_nonneg _) hBω.le
      _ = Bω := mul_one _
  have hτ0M : Measurable τ0 := hHM.stronglyMeasurable.integral_prod_right'.measurable
  have hτ0B : ∀ x, |τ0 x| ≤ Bω * lam.real Set.univ := by
    intro x
    have h := norm_integral_le_of_norm_le_const (μ := lam) (f := fun u => H (x,u)) (C := Bω)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hHB (x,u))
    rw [Real.norm_eq_abs] at h
    exact h
  have hF0M : Measurable F0 := hτ0M.comp measurable_fst
  have hz0 : ∀ᵐ z ∂ν, ∀ y, p0 (z,y) = phat (z,y) :=
    (Measure.ae_ae_of_ae_prod hp0ae).mono fun z hz => Measure.ae_count_iff.mp hz
  have hgEq : gphat =ᵐ[ν] g0 := by
    filter_upwards [hz0] with z hz
    change phat (z,true) / (phat (z,false) + phat (z,true)) =
      p0 (z,true) / (p0 (z,false) + p0 (z,true))
    rw [hz true,hz false]
  -- the linear map of a version of the anchor regression is the fibre integral
  have hLin : ∀ f : X × ℝ → ℝ, f =ᵐ[ν] g0 → ∀ᵐ x ∂μX, ∀ d : ℝ, wadLinearMap ω (x,d) f = τ0 x := by
    intro f hf
    have hx := Measure.ae_ae_of_ae_prod hf
    filter_upwards [hx] with x hxu d
    have hxu0 : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)), f (x,u) = g0 (x,u) :=
      hxu
    have hxu' : ∀ᵐ u ∂lam, f (x,u) = g0 (x,u) :=
      ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hxu0
    change (∫ u in (0 : ℝ)..1, -derivWithin ω (Set.Icc 0 1) u * f (x,u)) = ∫ u, H (x,u) ∂lam
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [hxu'] with u hu
    change -derivWithin ω (Set.Icc 0 1) u * f (x,u) = -derivWithin ω (Set.Icc 0 1) u * g0 (x,u)
    rw [hu]
  have hreal : 0 < intervalReference.real Set.univ := by
    unfold Measure.real
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ₂) (measure_ne_top _ _)
  have hk0M : Measurable k0 := (hcell false).add (hcell true)
  have hCM : ∀ x, condMean intervalReference k0 F0 x = τ0 x := by
    intro x
    have hkI : Integrable (fun d => k0 (x,d)) intervalReference :=
      Integrable.of_bound (hk0M.comp measurable_prodMk_left).aestronglyMeasurable (2*(2*u + l))
        (ae_of_all _ fun d => by
          rw [Real.norm_eq_abs]
          change |p0 ((x,d),false) + p0 ((x,d),true)| ≤ 2*(2*u + l)
          rw [abs_of_nonneg (by linarith [(hp0B ((x,d),false)).1,(hp0B ((x,d),true)).1])]
          linarith [(hp0B ((x,d),false)).2,(hp0B ((x,d),true)).2])
    have hlow : (∫ _d, l ∂intervalReference) ≤ ∫ d, k0 (x,d) ∂intervalReference :=
      integral_mono (integrable_const l) hkI (fun d => by
        change l ≤ p0 ((x,d),false) + p0 ((x,d),true)
        linarith [(hp0B ((x,d),false)).1,(hp0B ((x,d),true)).1])
    rw [integral_const,smul_eq_mul] at hlow
    have hkX : (∫ d, k0 (x,d) ∂intervalReference) ≠ 0 :=
      ((mul_pos hreal hl).trans_le hlow).ne'
    change (∫ d, τ0 x * k0 (x,d) ∂intervalReference) / (∫ d, k0 (x,d) ∂intervalReference) = τ0 x
    rw [integral_const_mul,mul_div_assoc,div_self hkX,mul_one]
  have hNonconst' : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, condMean intervalReference k0 F0 x = c := by
    rintro ⟨c,hc⟩
    apply hNonconst
    refine ⟨c,?_⟩
    filter_upwards [hc,hLin gphat hgEq] with x hcx hxd
    change wadLinearMap ω (x,(0 : ℝ)) gphat = c
    rw [hxd 0,← hCM x]
    exact hcx
  refine FiberReweighting.reweighting_direction_of_bounded_anchor μX intervalReference hμ₂
    (normalizedSelector μX l u Cd G Phat phat) model Phat p0 (l/2) (2*u + l) (half_pos hl)
    (by linarith) hp0Rep (by rw [hSelf]; exact hp0ae) hp0B hAnchor hModelRep
    continuousGammaSlice (wadAlphaSlice ω) _ F0 (Bω * lam.real Set.univ) hF0M
    (fun z => hτ0B z.1) hNonconst' ?_ ?_ ?_
  · intro ψ B _hψM hB hψB
    dsimp only
    intro hdF hMarg hCenter
    let d : RawDirection (X × ℝ) Bool :=
      (fun o => ψ o.1.1 * p0 o,fun z => ψ z.1 * (p0 (z,false) + p0 (z,true)))
    let K0 := 2*u + l + Cd
    let K := B * (2*K0) + 1
    have hK0 : 0 < K0 := by linarith [hd.1]
    have hK : 0 < K := by positivity
    have hBK : |B| * K0 ≤ K := by
      rw [abs_of_pos hB]
      change B * K0 ≤ B * (2*K0) + 1
      nlinarith [mul_pos hB hK0]
    have hDose0 := anchorVersion_dose_data G phat l u Cd hl hu hd hAnchorSlice
    have hDoseM := WadDoseDirectionRegularityDraft.raw_modulation_dose_data
      (p0,fun z => p0 (z,false) + p0 (z,true)) K0 hDose0 ψ B hψB
    have hdDose : ∀ x : X, ∀ y : Bool,
        ContDiffOn ℝ 1 (fun v => d.1 ((x,v),y)) (Set.Icc 0 1) ∧
        ∀ v ∈ Set.Icc (0 : ℝ) 1, |d.1 ((x,v),y)| ≤ K ∧
          |derivWithin (fun w => d.1 ((x,w),y)) (Set.Icc 0 1) v| ≤ K := by
      intro x y
      have h := hDoseM x y
      refine ⟨h.1,fun v hv => ?_⟩
      have h2 := h.2 v hv
      exact ⟨h2.1.trans hBK,h2.2.trans hBK⟩
    let qhat := marginalDensity (Measure.count : Measure Bool) phat
    have hq : RepresentsDensity ν (trainingMarginal Phat) qhat :=
      GeneralUpperBiasComponents.marginal_represents ν (Measure.count : Measure Bool) Phat phat hp
    have hRect := WadNormalizedRectangleDraft.normalized_presented_rectangle μX Phat phat qhat hp hq
      l u r Cd K hr hK hb hd G hG hAnchorSlice d d hdF hdF hMarg hMarg hCenter hCenter
      hdDose hdDose
    let ct := min (min (l/2) r/(4*K)) (Cd/(4*K))
    have hct : 0 < ct := hRect.1
    have hctBound : ct ≤ r/(4*K) := by
      calc
        ct ≤ min (l/2) r/(4*K) := min_le_left _ _
        _ ≤ r/(4*K) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hJB : ∀ᵐ o ∂continuousReference μX, |d.1 o| ≤ K := ae_of_all _ fun o => by
      change |ψ o.1.1 * p0 o| ≤ B * (2*K0) + 1
      rw [abs_mul]
      have hpo : |p0 o| ≤ 2*K0 := by
        rw [abs_of_nonneg (by linarith [(hp0B o).1])]
        change p0 o ≤ 2*(2*u + l + Cd)
        linarith [(hp0B o).2,hd.1]
      have := mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hB.le
      linarith
    have hTB : ∀ᵐ z ∂μX.prod intervalReference, |d.2 z| ≤ K := ae_of_all _ fun z => by
      change |ψ z.1 * (p0 (z,false) + p0 (z,true))| ≤ B * (2*K0) + 1
      rw [abs_mul]
      have hkz : |p0 (z,false) + p0 (z,true)| ≤ 2*K0 := by
        rw [abs_of_nonneg (by linarith [(hp0B (z,false)).1,(hp0B (z,true)).1])]
        change p0 (z,false) + p0 (z,true) ≤ 2*(2*u + l + Cd)
        linarith [(hp0B (z,false)).2,(hp0B (z,true)).2,hd.1]
      have := mul_le_mul (hψB z.1) hkz (abs_nonneg _) hB.le
      linarith
    have hDist : ∀ t : ℝ, |t| ≤ ct →
        densityDistance (continuousReference μX)
          (Definitions.twoParameterDensity phat d.1 d.1 t 0) phat ≤ ENNReal.ofReal r ∧
        densityDistance (μX.prod intervalReference)
          (Definitions.twoParameterDensity qhat d.2 d.2 t 0) qhat ≤ ENNReal.ofReal r := by
      intro t ht
      have htB := ht.trans hctBound
      have hZero : |(0 : ℝ)| ≤ r/(4*K) := by rw [abs_zero]; positivity
      exact ⟨WadTupleFeasibilityDraft.two_parameter_distance _ phat d.1 d.1 r K hr hK hJB hJB t 0
          htB hZero,
        WadTupleFeasibilityDraft.two_parameter_distance _ qhat d.2 d.2 r K hr hK hTB hTB t 0
          htB hZero⟩
    have hPath := DsLiftedFeasibilityComponents.joint_path_of_rectangle μX intervalReference
      (Measure.count : Measure Bool) (wadSliceClass l u Cd) model Phat (trainingMarginal Phat)
      (normalizedSelector μX l u Cd G Phat phat) (applicationDensity ν (fun _ => True))
      phat qhat hp hq (hModelRep _ _ hAnchor).1 (hModelRep _ _ hAnchor).2
      (fun R S hRS => (hModelRep R S hRS).1) (fun R S hRS => (hModelRep R S hRS).2)
      d ct r hct hRect.2 hDist
    exact ⟨AteRawDirectionComponents.finite_gauge_direction_mass_density _ _ d hdF hCenter.1
      hCenter.2,hPath⟩
  · intro s _hsm hs P Q _hPQ hpP _hqQ
    rw [hSelf] at hpP ⊢
    have hz : ∀ᵐ z ∂ν, ∀ y, normalizedSelector μX l u Cd G Phat phat P (z,y) =
        s z.1 * phat (z,y) :=
      (Measure.ae_ae_of_ae_prod hpP).mono fun z hz => Measure.ae_count_iff.mp hz
    constructor
    · filter_upwards [hz] with z hz
      change normalizedSelector μX l u Cd G Phat phat P (z,true) /
          (normalizedSelector μX l u Cd G Phat phat P (z,false) +
            normalizedSelector μX l u Cd G Phat phat P (z,true)) =
        phat (z,true) / (phat (z,false) + phat (z,true))
      rw [hz true,hz false,← mul_add,mul_div_mul_left _ _ (hs z.1).ne']
    · have hxI : ∀ᵐ x ∂μX,
          (∫ v in (0 : ℝ)..1, normalizedSelector μX l u Cd G Phat phat P ((x,v),false) +
            normalizedSelector μX l u Cd G Phat phat P ((x,v),true)) =
          s x * ∫ v in (0 : ℝ)..1, phat ((x,v),false) + phat ((x,v),true) := by
        filter_upwards [Measure.ae_ae_of_ae_prod hz] with x hxu
        have hxu0 : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)), ∀ y,
            normalizedSelector μX l u Cd G Phat phat P ((x,v),y) = s x * phat ((x,v),y) := hxu
        have hxu' : ∀ᵐ v ∂lam, ∀ y,
            normalizedSelector μX l u Cd G Phat phat P ((x,v),y) = s x * phat ((x,v),y) :=
          ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hxu0
        rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        apply integral_congr_ae
        filter_upwards [hxu'] with v hv
        change normalizedSelector μX l u Cd G Phat phat P ((x,v),false) +
            normalizedSelector μX l u Cd G Phat phat P ((x,v),true) =
          s x * (phat ((x,v),false) + phat ((x,v),true))
        rw [hv false,hv true]
        ring
      have hzI := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hxI
      filter_upwards [hz,hzI] with z hz hI
      change -derivWithin ω (Set.Icc 0 1) z.2 *
          (∫ v in (0 : ℝ)..1, normalizedSelector μX l u Cd G Phat phat P ((z.1,v),false) +
            normalizedSelector μX l u Cd G Phat phat P ((z.1,v),true)) /
          (normalizedSelector μX l u Cd G Phat phat P (z,false) +
            normalizedSelector μX l u Cd G Phat phat P (z,true)) =
        -derivWithin ω (Set.Icc 0 1) z.2 *
          (∫ v in (0 : ℝ)..1, phat ((z.1,v),false) + phat ((z.1,v),true)) /
          (phat (z,false) + phat (z,true))
      rw [hI,hz false,hz true]
      have key : ∀ c w I b1 b2 : ℝ, c ≠ 0 →
          w * (c * I) / (c*b1 + c*b2) = w * I / (b1 + b2) := by
        intro c w I b1 b2 hc
        rw [← mul_add,mul_left_comm,mul_div_mul_left _ _ hc]
      exact key (s z.1) _ _ _ _ (hs z.1).ne'
  · intro P Q hPQ hγ
    rw [hSelf] at hγ
    have hQac : (Q : Measure (X × ℝ)) ≪ ν := by
      rw [← (hModelRep P Q hPQ).2.2.2]
      exact withDensity_absolutelyContinuous _ _
    have hγ0 : Definitions.selectedGamma continuousGammaSlice
        (normalizedSelector μX l u Cd G Phat phat P) =ᵐ[ν] g0 := hγ.trans hgEq
    have hzL := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae
      (hLin _ hγ0)
    change (∫ z, wadLinearMap ω z (Definitions.selectedGamma continuousGammaSlice
      (normalizedSelector μX l u Cd G Phat phat P)) ∂(Q : Measure (X × ℝ))) =
        ∫ z, F0 z ∂(Q : Measure (X × ℝ))
    apply integral_congr_ae
    filter_upwards [hQac.ae_le hzL] with z hzd
    exact hzd z.2

set_option maxHeartbeats 1600000 in
-- the proof unpacks the application framework and calls the root-`n` theorem
/-- Under [the weighted-average-derivative conditions](hyp:hp,hr,hb,hd,hGM,hG,hAnchorSlice,hω,hNondeg,hξ),
if [the anchor's conditional weighted derivative is not almost everywhere
constant](hyp:hNonconst), [the lower rate for the integral form of the target on the normalized
model holds for all vanishing radius sequences](goal). -/
lemma integral_lower_rate_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (hAnchorSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ
    ConcreteLowerRateAllRadii χ γ α (normalizedModel μX l u Cd G Phat phat r) Phat
      (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  let : IsProbabilityMeasure intervalReference := ⟨by simp [intervalReference,Real.volume_Icc]⟩
  dsimp only
  let M := wadSliceClass l u Cd
  let ν := μX.prod intervalReference
  let μ := continuousReference μX
  let Qhat := trainingMarginal Phat
  let p := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity ν (fun _ => True)
  let model := normalizedModel μX l u Cd G Phat phat r
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma continuousGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha (wadAlphaSlice ω) (p R) (q S)
  let χ := Definitions.CsTargetFunctional (wadLinearMap ω) γ
  have hFloorRate := integral_lower_rate μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice
    ω hω hNondeg ξ 1 hξ one_pos
  have hFrame := integral_framework μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω 0
  have hAdAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference
      (Measure.count : Measure Bool) M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := fun PQ hPQ =>
    candidate_admissible μX l u Cd G Phat phat hp r PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX intervalReference (Measure.count : Measure Bool) M p q
      coupling = model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference
      (Measure.count : Measure Bool) M model p q hAdAll
  obtain ⟨_normG,_normK,_domain,_Φ,_rReg,_ct,_L1,_L2,_Lchi2,_Lchi3,_d0,_d1,_e0,_e1,_dc,
    _hNG,_hNK,_hModG,_hModK,hBase,hConv,hOwner,_⟩ := hFrame
  have hSelf : p Phat = phat := anchor_exact μX l u Cd G Phat phat
  have hQBounds := WadTargetCoefficientComponents.target_density_bounds μX l u Cd model Phat Qhat
    (p Phat) (q Qhat) hBase rfl
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨l/2,4*u,hBase.2.1,hBase.2.2.1,half_pos hb.1,
      (by obtain ⟨z,hz⟩ := hQBounds.exists; linarith [hz.1,hz.2,hb.1]),?_,?_⟩
    · rw [hSelf]
      exact hb.2.2.mono fun o ho => ⟨by linarith [ho.1,hb.1],by linarith [ho.2,hb.2.1]⟩
    · exact hQBounds.mono fun z hz => ⟨by linarith [hz.1,hb.1],hz.2⟩
  have hDir := wad_reweighting_direction μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice
    ω hω hNonconst
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := intervalReference) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge
      ((μX.prod intervalReference).prod (Measure.count : Measure Bool)))
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (valueγ := continuousGammaSlice) (valueα := wadAlphaSlice ω) (ξ := ξ) (χ := χ)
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

/-- Under [the weighted-average-derivative conditions](hyp:hp,hr,hb,hd,hGM,hG,hAnchorSlice,hω,hNondeg,hξ),
if [the anchor's conditional weighted derivative is not almost everywhere
constant](hyp:hNonconst), [the lower rate for the weighted average derivative on the normalized
model holds for all vanishing radius sequences](goal). -/
lemma normalized_actual_rate_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (hAnchorSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let p := normalizedSelector μX l u Cd G Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRateAllRadii χ γ α (normalizedModel μX l u Cd G Phat phat r) Phat
      (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  have hIntegral := integral_lower_rate_all_radii μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ hξ hNonconst
  have hEq := (target_representation μX l u Cd hb.1 G Phat phat hp r ω hω).2
  exact FloorFreeTransport.all_radii_congr_on_model _ _ _ Phat (trainingMarginal Phat) ξ
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false _ _ hEq hIntegral

set_option maxHeartbeats 1600000 in
-- the proof transfers the rate between models and density selectors
/-- Under [the weighted-average-derivative conditions](hyp:hp,hr,hb,hd,hGM,hG,hAnchorSlice,hω,hNondeg,hξ),
if [the anchor's conditional weighted derivative is not almost everywhere
constant](hyp:hNonconst), [the lower rate with the original density selector holds for all
vanishing radius sequences on the local class of laws with continuously differentiable densities](goal). -/
lemma c1_original_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (hAnchorSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u)))
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let pNew := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γOld := fun P => Definitions.selectedGamma continuousGammaSlice (pOld P)
  let γNew := fun P => Definitions.selectedGamma continuousGammaSlice (pNew P)
  let αOld := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pOld P) (q Q)
  let αNew := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pNew P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let full := noShiftLocalModel (applicationLawClass (continuousReference μX)
        (WadC1PresentationComponents.c1Domain Cd) phat r (l/2) (2*u))
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hγAnchor : γOld Phat = γNew Phat := by
    simp [γOld,γNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hαAnchor : αOld Phat (trainingMarginal Phat) = αNew Phat (trainingMarginal Phat) := by
    simp [αOld,αNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hNew : ConcreteLowerRateAllRadii χ γNew αNew full Phat (trainingMarginal Phat) ξ hξ' false :=
    FloorFreeTransport.all_radii_mono_model (normalizedModel μX l u Cd G Phat phat r) full
      (normalized_model_subset_c1 μX l u Cd G Phat phat hp r hb hd hGM hG hAnchorSlice)
      χ γNew αNew Phat (trainingMarginal Phat) ξ hξ' false
      (normalized_actual_rate_all_radii μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ hξ hNonconst)
  refine FloorFreeTransport.all_radii_congr_fitted full χ γOld γNew αOld αNew Phat
    (trainingMarginal Phat) ξ hξ' false ?_ hNew
  intro eg ea
  have heq := fitted_class_eq_c1 μX l u Cd G Phat phat hp hd.1 ω hω r q q
    (γOld Phat) (αOld Phat (trainingMarginal Phat)) eg ea
  simpa only [hγAnchor,hαAnchor] using heq

set_option maxHeartbeats 1600000 in
-- the proof transfers the rate between models and density selectors
/-- Under [the weighted-average-derivative conditions](hyp:hp,hr,hb,hd,hGM,hG,hAnchorSlice,hω,hNondeg,hξ),
if [the anchor's conditional weighted derivative is not almost everywhere
constant](hyp:hNonconst), [the lower rate with the original density selector holds for all
vanishing radius sequences on the local weak class intersected with the compatible continuously differentiable laws](goal). -/
lemma compatible_c1_original_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × Bool)) (phat : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat) (l u Cd r : ℝ) (hr : 0 < r)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (G : Set X) (hGM : MeasurableSet G) (hG : ∀ᵐ x ∂μX, x ∈ G)
    (hAnchorSlice : ∀ x ∈ G, (fun dy : ℝ × Bool => phat ((x,dy.1),dy.2)) ∈ wadSliceClass l u Cd)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (hNondeg : Assumptions.WadSlicingNondegeneracy μX)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalWeightedDerivative ω phat x = c) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
    ConcreteLowerRateAllRadii χ γ α
      (noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd})
      Phat (trainingMarginal Phat) ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let pOld := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
  let pNew := normalizedSelector μX l u Cd G Phat phat
  let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let γOld := fun P => Definitions.selectedGamma continuousGammaSlice (pOld P)
  let γNew := fun P => Definitions.selectedGamma continuousGammaSlice (pNew P)
  let αOld := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pOld P) (q Q)
  let αNew := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (pNew P) (q Q)
  let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.WadTarget μX P ω
  let full := noShiftLocalModel {P ∈ applicationLawClass (continuousReference μX)
        (WadWeakDomain μX Cd) phat r (l/2) (2*u) | P ∈ compatibleC1Laws μX Cd}
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hγAnchor : γOld Phat = γNew Phat := by
    simp [γOld,γNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hαAnchor : αOld Phat (trainingMarginal Phat) = αNew Phat (trainingMarginal Phat) := by
    simp [αOld,αNew,pOld,pNew,normalizedSelector,anchoredApplicationDensity]
  have hNew : ConcreteLowerRateAllRadii χ γNew αNew full Phat (trainingMarginal Phat) ξ hξ' false :=
    FloorFreeTransport.all_radii_mono_model (normalizedModel μX l u Cd G Phat phat r) full
      (normalized_model_subset_compatible_c1 μX l u Cd G Phat phat hp r hb hd hGM hG hAnchorSlice)
      χ γNew αNew Phat (trainingMarginal Phat) ξ hξ' false
      (normalized_actual_rate_all_radii μX Phat phat hp l u Cd r hr hb hd G hGM hG hAnchorSlice ω hω hNondeg ξ hξ hNonconst)
  refine FloorFreeTransport.all_radii_congr_fitted full χ γOld γNew αOld αNew Phat
    (trainingMarginal Phat) ξ hξ' false ?_ hNew
  intro eg ea
  have heq := fitted_class_eq_compatible_c1 μX l u Cd G Phat phat hp ω hω r q q
    (γOld Phat) (αOld Phat (trainingMarginal Phat)) eg ea
  simpa only [hγAnchor,hαAnchor] using heq

end Papers.GeneralFunctional.WadFloorFree
