module
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.GeneralFunctional.AttAllRadii
public import Papers.GeneralFunctional.RevisedRateTransport
public import Papers.GeneralFunctional.AteFloorFree
public import Papers.GeneralFunctional.ApeFloorFree
public import Papers.GeneralFunctional.SourceLocalModelDraft
public import Papers.GeneralFunctional.WadAllRadii
public import Papers.GeneralFunctional.LodFloorFree
public import Papers.GeneralFunctional.T13

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

/-- A sufficiently small density neighborhood obeys the original box, even
when a theorem used to construct it has different, looser density constants. -/
lemma application_subset_box_of_close {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (regular : (E → ℝ) → Prop) (phat : E → ℝ)
    (r lo hi a b : ℝ) (hr : 0 ≤ r)
    (hanchor : ∀ᵐ o ∂μ, a ≤ phat o ∧ phat o ≤ b)
    (hlo : lo ≤ a-r) (hhi : b+r ≤ hi) (oldlo oldhi : ℝ) :
    applicationLawClass μ regular phat r oldlo oldhi ⊆
      boundedDensityLaws μ regular lo hi := by
  rintro P ⟨p, hp, hreg, hdist, _⟩
  refine ⟨p, hp, hreg, ?_⟩
  have hd := Case1FeasibilityComponents.ae_abs_of_top_bound μ
    (fun o => p o-phat o) r hr hdist
  filter_upwards [hanchor, hd] with o ho hd
  constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2, ho.1, ho.2]

lemma floor_rate_mono {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (small large : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (hsub : small ⊆ large)
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (ξ cmin : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (h : ConcreteLowerRate χ γ α small P Q ξ cmin hξ quadratic) :
    ConcreteLowerRate χ γ α large P Q ξ cmin hξ quadratic := by
  obtain ⟨C, hC, hRate⟩ := h
  refine ⟨C, hC, ?_⟩
  intro eg ea hreg
  obtain ⟨N₀, hRate⟩ := hRate eg ea hreg
  refine ⟨N₀, ?_⟩
  intro N hN hpos
  have h := hRate N hN hpos
  simp only [csRiskAt, dif_pos hpos] at h ⊢
  exact h.trans (MainRateComponents.cs_minimax_mono_class _ _ _ _ _ _ _
    (AttRateTransportComponents.fitted_class_mono_model _ _ hsub _ _ _ _ _ _))

/-- The treated-covariate law has a bounded positive density derived from
overlap and the training marginal bounds. The witness is constructed here,
and its constants are not used to change the printed candidate slice box. -/
lemma att_derived_target_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (c l u : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => p (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => p (o.1.1, (o.1.2, o.2)))) l u) :
    ∃ L U : ℝ, ∃ q : X → ℝ,
      RepresentsDensity μX (attTargetLaw P) q ∧
      Assumptions.AttAnchorMarginalBounds (fun o => p (o.1.1, (o.1.2, o.2))) q L U := by
  let ell := l*c^2
  have hell : 0 < ell := mul_pos hb.1 (sq_pos_of_pos hc.1)
  have hcell : ∀ o, ell ≤ p o ∧ p o ≤ u := by
    intro o
    exact AteApplicationComponents.anchor_binary_cell_bounds
      (fun o => p (o.1.1, (o.1.2, o.2))) c l u hc hoverlap hb o.1 o.2.1 o.2.2
  have hpos := AttLawComponents.represented_treated_positive μX P p hp
    (ae_of_all _ fun o => hell.trans_le (hcell o).1)
  let δ := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
  have hδ := AttTargetDensityComponents.treated_mass_bounds μX P p hp ell u hell
    (ae_of_all _ hcell)
  have hδpos : 0 < δ := hδ.2.2.1
  let q := fun x => (p (x,(true,false))+p (x,(true,true))) / δ
  have hq := AttTargetDensityComponents.target_represents μX P p hp hpos
  have hqb (x : X) : 2*ell ≤ q x ∧ q x ≤ u/ell := by
    have hnlo : 2*ell ≤ p (x,(true,false))+p (x,(true,true)) := by
      linarith [(hcell (x,(true,false))).1, (hcell (x,(true,true))).1]
    have hnhi : p (x,(true,false))+p (x,(true,true)) ≤ 2*u := by
      linarith [(hcell (x,(true,false))).2, (hcell (x,(true,true))).2]
    constructor
    · apply (le_div_iff₀ hδpos).2
      exact (mul_le_mul_of_nonneg_left hδ.2.2.2 (by positivity)).trans
        (by simpa only [mul_one] using hnlo)
    · apply (div_le_iff₀ hδpos).2
      have hmul := mul_le_mul_of_nonneg_left hδ.1 (div_nonneg hb.2.1.le hell.le)
      have heq : (u/ell)*(2*ell) = 2*u := by field_simp
      rw [heq] at hmul
      exact hnhi.trans hmul
  refine ⟨min l (2*ell), max u (u/ell), q, hq, lt_min hb.1 (by positivity),
    hb.2.1.trans_le (le_max_left _ _), fun x => ?_⟩
  exact ⟨(min_le_left _ _).trans (hb.2.2 x).1,
    (hb.2.2 x).2.trans (le_max_left _ _),
    (min_le_right _ _).trans (hqb x).1,
    (hqb x).2.trans (le_max_right _ _)⟩

end Papers.GeneralFunctional.RevisedExamples

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

/-- The ATE bound under the printed common floor, without a compact-support premise. -/
theorem AteRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ cmin : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin) := by
  have hr : 0 < (lX*c^2)/2 := half_pos (mul_pos hmarginal.1 (sq_pos_of_pos hc.1))
  have h := (AteConcreteApplicationComponents.concrete_binary_application_and_lower_rate
    μX Phat phat hp c lX uX ((lX*c^2)/2) ξ cmin hc hoverlap hmarginal hr
    ⟨inferInstance, hnondeg⟩ hξ hfloor).2
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

/-- The final ATE sentence, for all vanishing radii and nonconstant anchor contrast. -/
theorem AteAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × Bool) × Bool)) (phat : (S × Bool) × Bool → ℝ)
    (hp : RepresentsDensity (binaryReference μX) Phat phat)
    (c lX uX ξ : ℝ)
    (hc : Assumptions.AteConstant c)
    (hoverlap : Assumptions.AteAnchorOverlap (binaryPropensity phat) (binaryArmMean phat) c)
    (hmarginal : Assumptions.AteAnchorMarginalBounds (binaryCovariateMass phat) lX uX)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
      AteFloorFree.binaryArmContrast phat x = a) :
    let l := lX * c ^ 2
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma binaryGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (binaryReference μX) (fun _ => True) (l/2) (2*uX))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ))) := by
  have hr : 0 < (lX*c^2)/2 := half_pos (mul_pos hmarginal.1 (sq_pos_of_pos hc.1))
  have hAC := outer_marginal_ac μX (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) Phat phat hp
  have hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, AteFloorFree.binaryArmContrast phat x = a := by
    rintro ⟨a, ha⟩
    exact hNonconst ⟨a, ha.filter_mono hAC.ae_le⟩
  have h := AteFloorFree.concrete_binary_lower_rate_all_radii
    μX Phat phat hp c lX uX ((lX*c^2)/2) ξ hc hoverlap hmarginal hr
    ⟨inferInstance, hnondeg⟩ hξ hNon
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.AteRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.AteAllRadii

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

/-- If the policy were the identity, its auxiliary would vanish almost
everywhere. Thus its positive norm already excludes the identity policy. -/
lemma ape_nonidentity_of_positive_norm {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × Bool)) (p : (X × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) P p)
    (τ : ℝ → ℝ) (l u lower upper : ℝ)
    (hb : Assumptions.ApeAnchorBounded μX p l u)
    (hτ : Assumptions.ApePolicyRegularity τ lower upper)
    (hnonzero : Assumptions.ApeAlphaNonzero P p τ (policyInverse τ)) :
    Assumptions.ApePolicyNonidentity τ := by
  classical
  by_contra hn
  have hid : ∀ d ∈ Set.Icc (0 : ℝ) 1, τ d = d := by
    intro d hd
    by_contra hne
    exact hn ⟨d, hd, hne⟩
  have hinv (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) : policyInverse τ d = d := by
    have h := ApeBoundedApplication.Policy.inverse_policy hτ hd
    rwa [hid d hd] at h
  have hderiv (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
      derivWithin τ (Set.Icc 0 1) d = 1 := by
    rw [derivWithin_congr hid (hid d hd)]
    exact derivWithin_id' d (Set.Icc 0 1) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) d hd)
  have hMass := ApeBoundedApplication.PopulationTransport.continuous_mass_represents μX P p hp
  have hAC : (trainingMarginal P : Measure (X × ℝ)) ≪ μX.prod intervalReference := by
    rw [← hMass.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hcells := (Measure.ae_ae_of_ae_prod hb.2.2).mono
    fun _ h => Measure.ae_count_iff.mp h
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hIprod := (Measure.quasiMeasurePreserving_snd
    (μ := μX) (ν := intervalReference)).ae hI
  have hzero : apeAlphaRaw p τ (policyInverse τ) =ᵐ[μX.prod intervalReference] 0 := by
    filter_upwards [hcells, hIprod] with z hz hI
    have hm : continuousMass p z.1 z.2 ≠ 0 := by
      dsimp only [continuousMass]
      have := (hz false).1
      have := (hz true).1
      linarith [hb.1]
    simp only [apeAlphaRaw, hinv z.2 hI, hderiv z.2 hI, abs_one, one_mul,
      div_self hm, sub_self, Pi.zero_apply]
  have hnorm : eLpNorm (apeAlphaRaw p τ (policyInverse τ)) 2
      (trainingMarginal P : Measure (X × ℝ)) = 0 := by
    rw [eLpNorm_congr_ae (hzero.filter_mono hAC.ae_le), eLpNorm_zero]
  exact (ne_of_gt hnonzero) hnorm

/-- The revised APE floor bound, with policy nonidentity derived. -/
theorem ApeRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ cmin : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hZI := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hI
  have hOI := (Measure.quasiMeasurePreserving_fst
    (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool))).ae hZI
  have hb : Assumptions.ApeAnchorBounded μX phat l u :=
    ⟨hpointwise.1,hpointwise.2.1,hOI.mono fun o ho => hpointwise.2.2 o.1.1 o.1.2 ho o.2⟩
  have hnotid := ape_nonidentity_of_positive_norm μX Phat phat hp τ l u τlower τupper
    hb hpolicy hnonzero
  have h := (SourceLocalModelDraft.ApePinned μX Phat phat hp τ l u τlower τupper ξ cmin
    hb hnondeg hpolicy hnotid hnonzero hξ hfloor).2.2
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

/-- The revised APE floor-free bound, with policy nonidentity derived. -/
theorem ApeAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (τ : ℝ → ℝ) (l u τlower τupper ξ : ℝ)
    (hpointwise : 0 < l ∧ l ≤ u ∧ ∀ x d, d ∈ Set.Icc (0 : ℝ) 1 →
      ∀ y, l ≤ phat ((x,d),y) ∧ phat ((x,d),y) ≤ u)
    (hnondeg : Assumptions.ApeSlicingNondegeneracy μX)
    (hpolicy : Assumptions.ApePolicyRegularity τ τlower τupper)
    (hnonzero : Assumptions.ApeAlphaNonzero Phat phat τ (policyInverse τ))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        ApeFloorFree.conditionalPolicyEffect τ phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (fun _ => True) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (apeAlphaSlice τ) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.ApeTarget μX P τ
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (fun _ => True) (l/2) (2*u))
      Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ))) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hZI := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hI
  have hOI := (Measure.quasiMeasurePreserving_fst
    (μ := μX.prod intervalReference) (ν := (Measure.count : Measure Bool))).ae hZI
  have hb : Assumptions.ApeAnchorBounded μX phat l u :=
    ⟨hpointwise.1,hpointwise.2.1,hOI.mono fun o ho => hpointwise.2.2 o.1.1 o.1.2 ho o.2⟩
  have hnotid := ape_nonidentity_of_positive_norm μX Phat phat hp τ l u τlower τupper
    hb hpolicy hnonzero
  have hAC := outer_marginal_ac μX intervalReference (Measure.count : Measure Bool)
    Phat phat hp
  have hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, ApeFloorFree.conditionalPolicyEffect τ phat x = a := by
    rintro ⟨a, ha⟩
    exact hNonconst ⟨a, ha.filter_mono hAC.ae_le⟩
  have h := ApeFloorFree.ApePinnedAllRadii μX Phat phat hp τ l u τlower τupper ξ
    hb hnondeg hpolicy hnotid hnonzero hξ hNon
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.ApeRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.ApeAllRadii

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

/-- The revised WAD floor bound on the stated C1 density-box class. -/
theorem WadRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ cmin : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (Assumptions.ExampleRadiusRegime cmin) := by
  have h := SourceLocalModelDraft.WadLocalC1Pinned μX Phat phat hp l u Cd hb hd ω hω
    hnondeg ξ cmin hξ hfloor
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

/-- The revised WAD floor-free bound on the stated C1 density-box class. -/
theorem WadAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × Bool)) (phat : (S × ℝ) × Bool → ℝ)
    (hp : RepresentsDensity (continuousReference μX) Phat phat)
    (ω : ℝ → ℝ) (hω : WadWeight ω) (l u Cd ξ : ℝ)
    (hd : Assumptions.WadAnchorDensityDerivative phat Cd)
    (hb : Assumptions.WadAnchorDensityBounds μX phat l u)
    (hnondeg : Assumptions.WadSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure S),
        WadFloorFree.conditionalWeightedDerivative ω phat x = a) :
    let p := anchoredApplicationDensity (continuousReference μX) (WadWeakDomain μX Cd) Phat phat
    let q := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma continuousGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha (wadAlphaSlice ω) (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.WadTarget μX P ω
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (continuousReference μX) (WadC1PresentationComponents.c1Domain Cd)
        (l/2) (2*u)) Phat ξ false (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ))) := by
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  have hAC := outer_marginal_ac μX intervalReference (Measure.count : Measure Bool)
    Phat phat hp
  have hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, WadFloorFree.conditionalWeightedDerivative ω phat x = a := by
    rintro ⟨a, ha⟩
    exact hNonconst ⟨a, ha.filter_mono hAC.ae_le⟩
  have h := (WadFloorFree.WadAllRadii μX Phat phat hp ω hω l u Cd ξ
    hd hb hnondeg hξ hNon).2.2.1
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ h

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.WadRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.WadAllRadii

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

lemma binary_ratio_overlap (a b l u : ℝ) (hl : 0 < l) (hlu : l ≤ u)
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) :
    l / (4*u) ≤ a / (a+b) ∧ a / (a+b) ≤ 1-l/(4*u) := by
  have hu : 0 < u := hl.trans_le hlu
  have hab : 0 < a+b := by linarith
  have lower (a b : ℝ) (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) :
      l/(4*u) ≤ a/(a+b) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*u) (by linarith : 0 < a+b)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) hu.le,
      mul_nonneg hl.le (sub_nonneg.mpr ha.2),
      mul_nonneg hl.le (sub_nonneg.mpr hb.2), mul_pos hl hu]
  refine ⟨lower a b ha hb, ?_⟩
  have h := lower b a hb ha
  rw [add_comm b a] at h
  have hid : a/(a+b) + b/(a+b) = 1 := by rw [← add_div, div_self hab.ne']
  linarith

/-- Joint density bounds imply overlap. A smaller strict margin also covers
the case of equal lower and upper density bounds. -/
lemma lod_overlap_of_density {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (P : ProbabilityMeasure ((X × Bool) × Bool))
    (p : (X × Bool) × Bool → ℝ) (l u : ℝ)
    (hb : Assumptions.LodAnchorDensity μX P p l u) :
    Assumptions.LodOverlap P p (l/(4*u)) := by
  have hl := hb.2.1
  have hu : 0 < u := hl.trans_le hb.2.2.1
  refine ⟨div_pos hl (by positivity), ?_, ae_of_all _ fun x => ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 4*u)).2
    linarith [hb.2.2.1]
  have hcell := hb.2.2.2
  have hmass (d : Bool) : 2*l ≤ binaryTreatmentMass p x d ∧
      binaryTreatmentMass p x d ≤ 2*u := by
    dsimp only [binaryTreatmentMass]
    constructor <;> linarith [(hcell ((x,d),false)).1, (hcell ((x,d),true)).1,
      (hcell ((x,d),false)).2, (hcell ((x,d),true)).2]
  have ht := binary_ratio_overlap (binaryTreatmentMass p x true)
    (binaryTreatmentMass p x false) (2*l) (2*u) (by positivity)
    (by linarith [hb.2.2.1]) (hmass true) (hmass false)
  have heq : (2*l)/(4*(2*u)) = l/(4*u) := by ring
  rw [heq] at ht
  refine ⟨?_, ?_, fun d => ?_⟩
  · simpa only [binaryPropensity, binaryCovariateMass, add_comm] using ht.1
  · simpa only [binaryPropensity, binaryCovariateMass, add_comm] using ht.2
  · simpa only [binaryArmMean, binaryTreatmentMass, add_comm] using
      binary_ratio_overlap (p ((x,d),true)) (p ((x,d),false)) l u hl hb.2.2.1
        (hcell ((x,d),true)) (hcell ((x,d),false))

/-- The revised LOD floor bound on the printed density-box class. -/
theorem LodRadiusFloor (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u cmin : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hfloor : 0 < cmin) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := fun P (_Q : ProbabilityMeasure (AteCube K × Bool)) =>
      Definitions.LodTarget (ateCubeReference K) P
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.ExampleRadiusRegime cmin εγ εα → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _)) := by
  let x₀ : AteCube K := ⟨fun _ => 0, fun _ => by constructor <;> norm_num⟩
  have hlu : l ≤ u := (hb ((x₀,false),false)).1.trans (hb ((x₀,false),false)).2
  have hAnchor : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u :=
    ⟨hp,hl,hlu,hb⟩
  have hOverlap := lod_overlap_of_density (ateCubeReference K) Phat phat l u hAnchor
  have hNondeg : Assumptions.LodCovariateNondegeneracy K :=
    ⟨LodCubeComponents.reference_nondegenerate K hK (K+1)⟩
  obtain ⟨r, _hr, _hcap, _hFrame, C, hC, hRate⟩ :=
    Papers.GeneralFunctional.Lod K hK Phat phat l u (l/(4*u)) cmin
      hAnchor hOverlap hnonzero hNondeg hfloor
  dsimp only
  refine ⟨C, hC, ?_⟩
  intro eg ea hRegime
  obtain ⟨N₀, hRate⟩ := hRate eg ea hRegime
  refine ⟨N₀, ?_⟩
  intro N hN hpos
  apply (hRate N hN hpos).trans
  apply iInf_mono
  intro f
  apply iSup_le
  intro P
  refine le_iSup_of_le ⟨P.val, ?_⟩ ?_
  · exact ⟨⟨application_subset_bounded _ _ _ _ _ _ P.property.1.1, P.property.1.2⟩,
      P.property.2⟩
  · exact le_rfl

/-- The revised LOD floor-free bound on the printed density-box class. -/
theorem LodAllRadii (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u : ℝ)
    (hp : RepresentsDensity (binaryReference (ateCubeReference K)) Phat phat)
    (hl : 0 < l) (hb : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (hNonconst : ¬ ∃ a : ℝ,
      ∀ᵐ x ∂(trainingMarginal (trainingMarginal Phat) : Measure (AteCube K)),
        LodFloorFree.lodContrast phat x = a) :
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := boundedDensityLaws (binaryReference (ateCubeReference K)) (fun _ => True) (l/2) (2*u)
    let model := noShiftLocalModel laws
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
        ⨅ f : {f : (Fin n → ((AteCube K × Bool) × Bool)) → ℝ // Measurable f},
          ⨆ P : {P : ProbabilityMeasure ((AteCube K × Bool) × Bool) |
            (P, trainingMarginal P) ∈ fittedUncertaintyClass model γ α
              (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)},
            ∫⁻ sample, ENNReal.ofReal |f.val sample - Definitions.LodTarget (ateCubeReference
              K) P.val|
              ∂Measure.pi (fun _ : Fin n => (P.val : Measure _)) := by
  let x₀ : AteCube K := ⟨fun _ => 0, fun _ => by constructor <;> norm_num⟩
  have hlu : l ≤ u := (hb ((x₀,false),false)).1.trans (hb ((x₀,false),false)).2
  have hAnchor : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u :=
    ⟨hp,hl,hlu,hb⟩
  have hOverlap := lod_overlap_of_density (ateCubeReference K) Phat phat l u hAnchor
  have hNondeg : Assumptions.LodCovariateNondegeneracy K :=
    ⟨LodCubeComponents.reference_nondegenerate K hK (K+1)⟩
  let : IsProbabilityMeasure (ateCubeReference K) := AteCubeComponents.reference_probability K
  have hAC := outer_marginal_ac (ateCubeReference K) (Measure.count : Measure Bool)
    (Measure.count : Measure Bool) Phat phat hAnchor.1
  have hNon : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, LodFloorFree.lodContrast phat x = a := by
    rintro ⟨a, ha⟩
    exact hNonconst ⟨a, ha.filter_mono hAC.ae_le⟩
  obtain ⟨r, _hr, _hcap, C, hC, hRate⟩ :=
    LodFloorFree.LodAllRadii K hK Phat phat l u (l/(4*u)) hAnchor hOverlap hnonzero hNondeg hNon
  dsimp only
  refine ⟨C, hC, ?_⟩
  intro eg ea hRegime
  obtain ⟨N₀, hRate⟩ := hRate eg ea hRegime
  refine ⟨N₀, ?_⟩
  intro N hN hpos
  apply (hRate N hN hpos).trans
  apply iInf_mono
  intro f
  apply iSup_le
  intro P
  refine le_iSup_of_le ⟨P.val, ?_⟩ ?_
  · exact ⟨⟨application_subset_bounded _ _ _ _ _ _ P.property.1.1, P.property.1.2⟩,
      P.property.2⟩
  · exact le_rfl

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.LodRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.LodAllRadii

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

/-- The distribution-shift bound with the printed floor, original density
box and one-sample experiment. -/
theorem DsRadiusFloor (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × Bool)) (phat : S × Bool → ℝ)
    (F₁ F₂ : ProbabilityMeasure S) (f₁ f₂ : S → ℝ)
    (hf₁ : RepresentsDensity μX F₁ f₁) (hf₂ : RepresentsDensity μX F₂ f₂)
    (l u CF ξ cmin : ℝ)
    (hb : Assumptions.AnchorDensityBounds (μX.prod (Measure.count : Measure Bool)) μX
      Phat (trainingMarginal Phat) phat
      (fun x => phat (x,false) + phat (x,true)) l u)
    (hknown : ∀ x, |f₁ x| ≤ CF ∧ |f₂ x| ≤ CF)
    (hdistinct : F₁ ≠ F₂)
    (hnondeg : Assumptions.DsSlicingNondegeneracy μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hfloor : 0 < cmin) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure Bool))
      (fun _ => True) Phat phat
    let γ := fun P => binaryMean (p P)
    let α := fun P (_Q : ProbabilityMeasure S) x =>
      (f₂ x - f₁ x) / (p P (x,false) + p P (x,true))
    let χ := fun P (_Q : ProbabilityMeasure S) => Definitions.DsTarget μX P F₁ F₂
    singleSampleLowerRate χ γ α
      (boundedDensityLaws (μX.prod (Measure.count : Measure Bool))
        (fun _ => True) (l/2) (2*u))
      Phat ξ false (Assumptions.ExampleRadiusRegime cmin) := by
  have hp := hb.1
  have hJoint : 0 < l ∧ l ≤ u ∧ ∀ᵐ o ∂μX.prod (Measure.count : Measure Bool),
      l ≤ phat o ∧ phat o ≤ u := ⟨hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1⟩
  have hI := DensityPresentationComponents.represented_density_integrable μX F₁ f₁ hf₁
  have hmass := EqdFeasibilityComponents.represented_density_integral μX F₁ f₁ hf₁
  have hle := integral_mono_ae hI (integrable_const CF)
    (ae_of_all μX fun x => (le_abs_self (f₁ x)).trans (hknown x).1)
  rw [hmass] at hle
  have hCF : 0 < CF := by
    simpa only [integral_const, probReal_univ, one_smul] using
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hle)
  obtain ⟨r, _hr, _hcap, _hFrame, hRate⟩ := Papers.GeneralFunctional.Ds.{0,0}
    μX Phat phat hp F₁ F₂ f₁ f₂ hf₁ hf₂ l u CF ξ cmin
    hJoint ⟨hCF, hknown⟩ hdistinct hnondeg hξ hfloor
  exact single_rate_of_cs_rate _ _ _ _ _ (application_subset_bounded _ _ _ _ _ _)
    Phat ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false _ hRate

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.DsRadiusFloor

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples
open LateF4CausalRepair

/-- Both ATT targets under the radius floor, with the treated-law bound derived and the original slice box retained. -/
theorem att_floor_ratesPointwise
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => phat (o.1.1, (o.1.2, o.2)))) l u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
(ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false) ∧
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨L, U, qWitness, hqWitness, hBounds⟩ :=
    att_derived_target_bounds μX Phat phat hp c l u hc hoverlap hb
  let ell := l*c^2
  have hell : 0 < ell := mul_pos hb.1 (sq_pos_of_pos hc.1)
  let r := min (ell/2) u
  have hr : 0 < r := lt_min (half_pos hell) hb.2.1
  have hcell : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),
      ell ≤ phat o ∧ phat o ≤ u := ae_of_all _ fun o =>
    AteApplicationComponents.anchor_binary_cell_bounds
      (fun o => phat (o.1.1, (o.1.2, o.2))) c l u hc hoverlap hb o.1 o.2.1 o.2.2
  have hsub := application_subset_box_of_close
    (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat
    r (ell/2) (2*u) ell u hr.le hcell
    (by have := min_le_left (ell/2) u; dsimp only [r]; linarith)
    (by have := min_le_right (ell/2) u; dsimp only [r]; linarith)
    (L*c^2/2) (2*U)
  have hpair : coupledApplicationClass
      (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (L*c^2/2) (2*U)) attTargetLaw ⊆
      coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (ell/2) (2*u)) attTargetLaw := fun _ h => ⟨hsub h.1, h.2⟩
  have h := AttSuppliedDensityComponents.AttSuppliedTargetDensityForRadius.{0,0}
    μX Phat phat hp c L U ξ cmin hc hoverlap qWitness hqWitness hBounds
    ⟨inferInstance, hnondeg⟩ hξ hfloor r hr
  exact ⟨floor_rate_mono _ _ hpair _ _ _ _ _ _ _ _ _ h.2.1,
    floor_rate_mono _ _ hpair _ _ _ _ _ _ _ _ _ h.2.2⟩

/-- The printed ATT sentence for the control mean among treated units. -/
theorem AttRadiusFloorPointwise
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => phat (o.1.1, (o.1.2, o.2)))) l u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact (att_floor_ratesPointwise K S μX _hUniform Phat phat hp c l u ξ cmin hc hoverlap hb
    hnondeg hξ hfloor).1

/-- The printed ATT sentence for the full ATT target. -/
theorem AttThetaRadiusFloorPointwise
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => phat (o.1.1, (o.1.2, o.2)))) l u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact (att_floor_ratesPointwise K S μX _hUniform Phat phat hp c l u ξ cmin hc hoverlap hb
    hnondeg hξ hfloor).2

/-- The final ATT sentence, under the printed non-affinity condition and with no radius floor. -/
theorem AttAllRadiiPointwise
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1, (o.1.2, o.2))) c)
    (hb : Assumptions.AteAnchorMarginalBounds
      (binaryCovariateMass (fun o => phat (o.1.1, (o.1.2, o.2)))) l u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a b : ℝ, ∀ᵐ x ∂(trainingMarginal Phat : Measure S),
      binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x *
        binaryArmMean (fun o => phat (o.1.1, (o.1.2, o.2))) false x =
      a + b * binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x) :
    ConcreteLowerRateAllRadii (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨L, U, qWitness, hqWitness, hBounds⟩ :=
    att_derived_target_bounds μX Phat phat hp c l u hc hoverlap hb
  let ell := l*c^2
  have hell : 0 < ell := mul_pos hb.1 (sq_pos_of_pos hc.1)
  let r := min (ell/2) u
  have hr : 0 < r := lt_min (half_pos hell) hb.2.1
  have hcell : ∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)),
      ell ≤ phat o ∧ phat o ≤ u := ae_of_all _ fun o =>
    AteApplicationComponents.anchor_binary_cell_bounds
      (fun o => phat (o.1.1, (o.1.2, o.2))) c l u hc hoverlap hb o.1 o.2.1 o.2.2
  have hsub := application_subset_box_of_close
    (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True) phat
    r (ell/2) (2*u) ell u hr.le hcell
    (by have := min_le_left (ell/2) u; dsimp only [r]; linarith)
    (by have := min_le_right (ell/2) u; dsimp only [r]; linarith)
    (L*c^2/2) (2*U)
  have hpair : coupledApplicationClass
      (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (L*c^2/2) (2*U)) attTargetLaw ⊆
      coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (ell/2) (2*u)) attTargetLaw := fun _ h => ⟨hsub h.1, h.2⟩
  have hMarg := GeneralUpperBiasComponents.marginal_represents μX
    (Measure.count : Measure (Bool × Bool)) Phat phat hp
  have hAC : (trainingMarginal Phat : Measure S) ≪ μX := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hNon : ¬ ∃ a b : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x *
        binaryArmMean (fun o => phat (o.1.1, (o.1.2, o.2))) false x =
      a + b * binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x := by
    rintro ⟨a, b, h⟩
    exact hNonconst ⟨a, b, h.filter_mono hAC.ae_le⟩
  have h := AttFloorFree.concrete_att_flat_control_all_radii μX Phat phat hp
    c L U r hc hoverlap hBounds ⟨inferInstance, hnondeg⟩ hr ξ hξ hNon
  exact FloorFreeTransport.all_radii_mono_model _ _ hpair _ _ _ _ _ _ _ _ h

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.AttRadiusFloorPointwise
#print axioms Papers.GeneralFunctional.RevisedExamples.AttThetaRadiusFloorPointwise
#print axioms Papers.GeneralFunctional.RevisedExamples.AttAllRadiiPointwise

namespace Papers.GeneralFunctional.RevisedExamples

/-- The score in the revised WAD definition, including its zero-weight branch. -/
noncomputable def wadScore (ω : ℝ → ℝ) (d : ℝ) : ℝ :=
  if 0 < ω d then -derivWithin ω (Set.Icc 0 1) d / ω d else 0

/-- The score times the weight equals the negative derivative almost
everywhere, including interior zeros of the weight. Endpoint values do not
affect the integral or nuisance L2 classes. -/
lemma wad_score_weight (ω : ℝ → ℝ) (hω : WadWeight ω) :
    (fun d => wadScore ω d * ω d) =ᵐ[intervalReference]
      (fun d => -derivWithin ω (Set.Icc 0 1) d) := by
  have hI : ∀ᵐ d ∂intervalReference, d ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold intervalReference
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Icc 0 1)]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hI] with d hd
  by_cases hpos : 0 < ω d
  · simp only [wadScore, if_pos hpos, div_mul_cancel₀ _ (ne_of_gt hpos)]
  · have hz : ω d = 0 := le_antisymm (le_of_not_gt hpos)
      (hω.2.1.2.1 d ⟨hd.1.le, hd.2.le⟩)
    have hmin : IsLocalMin ω d :=
      (show IsMinOn ω (Set.Icc 0 1) d from fun x hx => by
        rw [hz]
        exact hω.2.1.2.1 x hx).isLocalMin (Icc_mem_nhds hd.1 hd.2)
    have hderiv : derivWithin ω (Set.Icc 0 1) d = 0 := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hd.1 hd.2), hmin.deriv_eq_zero]
    simp only [wadScore, if_neg hpos, zero_mul, hderiv, neg_zero]

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.wad_score_weight

namespace Papers.GeneralFunctional.RevisedExamples

/-- The implemented WAD linear map is exactly the paper's integral with the
revised score, for every integrand. -/
lemma wad_linear_map_score {X : Type*} (ω : ℝ → ℝ) (hω : WadWeight ω)
    (z : X × ℝ) (h : X × ℝ → ℝ) :
    wadLinearMap ω z h = ∫ d in (0 : ℝ)..1, wadScore ω d * h (z.1,d) * ω d := by
  unfold wadLinearMap
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [restrict_Ioc_eq_restrict_Icc]
  apply integral_congr_ae
  filter_upwards [wad_score_weight ω hω] with d hd
  rw [← hd]
  ring

end Papers.GeneralFunctional.RevisedExamples

namespace Papers.GeneralFunctional.RevisedExamples
open LateF4CausalRepair

lemma att_nice_from_conditionals {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (p : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P p)
    (c l u : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions P c)
    (hb : 0 < l ∧ ∀ x, l ≤ binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2))) x ≤ u) :
    ∃ pNice, RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P pNice ∧
      pNice =ᵐ[μX.prod (Measure.count : Measure (Bool × Bool))] p ∧
      Assumptions.AttAnchorOverlap (fun o => pNice (o.1.1,(o.1.2,o.2))) c ∧
      Assumptions.AteAnchorMarginalBounds
        (binaryCovariateMass (fun o => pNice (o.1.1,(o.1.2,o.2)))) l u := by
  classical
  let x₀ : X := Classical.choice (nonempty_of_isProbabilityMeasure μX)
  have hu : 0 < u := hb.1.trans_le ((hb.2 x₀).1.trans (hb.2 x₀).2)
  have hMass : ∀ᵐ x ∂μX, 0 < attMass p x := ae_of_all _ fun x => by
    have h := hb.1.trans_le (hb.2 x).1
    simpa only [attMass,binaryCovariateMass,binaryTreatmentMass,add_assoc] using h
  have hAE := (att_overlap_iff_actual_conditional_versions μX P p hp hMass c hc).mpr hoverlap
  let q := binaryCovariateMass (fun o => p (o.1.1,(o.1.2,o.2)))
  have hBounds : Assumptions.AttAnchorMarginalBounds
      (fun o => p (o.1.1,(o.1.2,o.2))) q l u :=
    ⟨hb.1,hu,fun x => ⟨(hb.2 x).1,(hb.2 x).2,(hb.2 x).1,(hb.2 x).2⟩⟩
  obtain ⟨pNice,hpNice,hEq,_hMass,hOverlap,hBounds,_hClasses⟩ :=
    att_bounded_anchor_version μX P p hp q c l u hc hBounds hAE
  exact ⟨pNice,hpNice,hEq,hOverlap,hBounds.1,hBounds.2.1,
    fun x => ⟨(hBounds.2.2 x).1,(hBounds.2.2 x).2.1⟩⟩

theorem att_floor_rates
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
(ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false) ∧
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨pNice,hpNice,hEq,hOverlap,hMarginal⟩ :=
    att_nice_from_conditionals μX Phat phat hp c l u hc hoverlap hb
  let laws := boundedDensityLaws (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) (l*c^2/2) (2*u)
  have hlo : 0 < l*c^2/2 := half_pos (mul_pos hb.1 (sq_pos_of_pos hc.1))
  have hLaws : ∀ P ∈ laws, ∃ ρ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
      (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0 < ρ o) := by
    rintro P ⟨ρ,hρ,_hreg,hBox⟩
    exact ⟨ρ,hρ,hBox.mono fun _ h => hlo.trans_le h.1⟩
  have h := att_floor_ratesPointwise K S μX _hUniform Phat pNice hpNice c l u ξ cmin hc
    hOverlap hMarginal hnondeg hξ hfloor
  have hCongr := att_selected_rates_congr μX Phat (attTargetLaw Phat) pNice phat
    hpNice.1 hp.1 hEq laws hLaws ξ cmin ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false
  exact ⟨hCongr.1.mp h.1,hCongr.2.mp h.2⟩

theorem AttRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact (att_floor_rates K S μX _hUniform Phat phat hp c l u ξ cmin hc hoverlap hb
    hnondeg hξ hfloor).1

theorem AttThetaRadiusFloor
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ cmin : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    ConcreteLowerRate (attSelectedTheta μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ cmin ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  exact (att_floor_rates K S μX _hUniform Phat phat hp c l u ξ cmin hc hoverlap hb
    hnondeg hξ hfloor).2

theorem AttAllRadii
    (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (hb : 0 < l ∧ ∀ x,
      l ≤ binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ∧
      binaryCovariateMass (fun o => phat (o.1.1,(o.1.2,o.2))) x ≤ u)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a b : ℝ, ∀ᵐ x ∂(trainingMarginal Phat : Measure S),
      binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x *
        binaryArmMean (fun o => phat (o.1.1, (o.1.2, o.2))) false x =
      a + b * binaryPropensity (fun o => phat (o.1.1, (o.1.2, o.2))) x) :
    ConcreteLowerRateAllRadii (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat phat) (attSelectedAlpha μX Phat phat)
      (coupledApplicationClass (boundedDensityLaws
        (μX.prod (Measure.count : Measure (Bool × Bool))) (fun _ => True)
        (l*c^2/2) (2*u)) attTargetLaw)
      Phat (attTargetLaw Phat) ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  obtain ⟨pNice,hpNice,hEq,hOverlap,hMarginal⟩ :=
    att_nice_from_conditionals μX Phat phat hp c l u hc hoverlap hb
  let laws := boundedDensityLaws (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) (l*c^2/2) (2*u)
  have hlo : 0 < l*c^2/2 := half_pos (mul_pos hb.1 (sq_pos_of_pos hc.1))
  have hLaws : ∀ P ∈ laws, ∃ ρ,
      RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P ρ ∧
      (∀ᵐ o ∂μX.prod (Measure.count : Measure (Bool × Bool)), 0 < ρ o) := by
    rintro P ⟨ρ,hρ,_hreg,hBox⟩
    exact ⟨ρ,hρ,hBox.mono fun _ h => hlo.trans_le h.1⟩
  have hMarg := GeneralUpperBiasComponents.marginal_represents μX
    (Measure.count : Measure (Bool × Bool)) Phat phat hp
  have hAC : (trainingMarginal Phat : Measure S) ≪ μX := by
    rw [← hMarg.2.2]
    exact withDensity_absolutelyContinuous _ _
  have hCells := (att_density_sections_congr_ae μX pNice phat hEq).filter_mono hAC.ae_le
  have hNonNice : ¬ ∃ a b : ℝ, ∀ᵐ x ∂(trainingMarginal Phat : Measure S),
      binaryPropensity (fun o => pNice (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => pNice (o.1.1,(o.1.2,o.2))) false x =
      a+b*binaryPropensity (fun o => pNice (o.1.1,(o.1.2,o.2))) x := by
    rintro ⟨a,b,h⟩
    apply hNonconst
    refine ⟨a,b,?_⟩
    filter_upwards [h,hCells] with x hx hcells
    simpa only [binaryPropensity,binaryArmMean,binaryTreatmentMass,binaryCovariateMass,hcells]
      using hx
  have h := AttAllRadiiPointwise K S μX _hUniform Phat pNice hpNice c l u ξ hc
    hOverlap hMarginal hnondeg hξ hNonNice
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hStep := FloorFreeTransport.all_radii_congr_on_model
    (coupledApplicationClass laws attTargetLaw)
    (attSelectedGamma μX Phat pNice) (attSelectedAlpha μX Phat pNice)
    Phat (attTargetLaw Phat) ξ hξ' false
    (attSelectedControlTarget μX Phat phat) (attSelectedControlTarget μX Phat pNice)
    (fun RS hRS => ((att_selected_targets_congr μX Phat pNice phat hEq laws hLaws RS hRS).1).symm) h
  exact FloorFreeTransport.all_radii_congr_fitted (coupledApplicationClass laws attTargetLaw)
    (attSelectedControlTarget μX Phat phat)
    (attSelectedGamma μX Phat phat) (attSelectedGamma μX Phat pNice)
    (attSelectedAlpha μX Phat phat) (attSelectedAlpha μX Phat pNice)
    Phat (attTargetLaw Phat) ξ hξ' false
    (fun eg ea => (att_selected_fitted_class_congr μX Phat (attTargetLaw Phat) pNice phat
      hpNice.1 hp.1 hEq laws hLaws eg ea).symm) hStep

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.AttRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.AttThetaRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.AttAllRadii
