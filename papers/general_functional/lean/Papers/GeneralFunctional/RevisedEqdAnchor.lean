module
public import Papers.GeneralFunctional.Helpers.EQDModel
public import Papers.GeneralFunctional.EqdAnchorComponents
public import Papers.GeneralFunctional.SuppliedEqdQuantileComponents
public import Papers.GeneralFunctional.Helpers.EQDQuantile

@[expose] public section

section
-- Source: Helpers/EQDModel.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd

open Papers.GeneralFunctional

variable {X : Type*} [MeasurableSpace X]

namespace Assumptions

open Papers.GeneralFunctional.Assumptions

def EqdDensityDifferentiability (p : (X × ℝ) × ℝ → ℝ) : Prop :=
  (∀ x y, y ∈ Set.Icc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun v => p ((x, v), y)) (Set.Icc 0 1) t ∧
    DifferentiableWithinAt ℝ
      (fun v => derivWithin (fun s => p ((x, t), s)) (Set.Icc 0 1) v)
      (Set.Icc 0 1) y) ∧
  ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun v => p ((x, t), v)) (Set.Icc 0 1) y

end Assumptions

end Papers.GeneralFunctional.RevisedEqd

end

section
-- Source: EqdAnchorComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdAnchorComponents

open Papers.GeneralFunctional.EqdAnchorComponents

lemma smooth_sections {X : Type*} (p : (X × ℝ) × ℝ → ℝ)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p) (x : X) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (fun t => p ((x,t),y)) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y => p ((x,t),y)) (Set.Icc 0 1) := by
  have hcont := mixed_basic_continuity p hm x
  refine ⟨?_,?_⟩
  · intro y hy
    apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
    refine ⟨fun t ht => (hc.1 x y hy t ht).1, ?_⟩
    exact hcont.2.1.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,hy⟩)
  · intro t ht
    have hdf : ContDiffOn ℝ 1 (derivWithin (fun y => p ((x,t),y)) (Set.Icc 0 1)) (Set.Icc 0 1) := by
      apply (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
      refine ⟨?_,?_⟩
      · obtain ⟨C,hC⟩ := hm (0 : Fin 2) (1 : Fin 4)
        intro y hy
        have hh := ((hC x).1 t ht y hy).1 (by norm_num)
        simpa only [Fin.val_one,iteratedDerivWithin_one] using hh.differentiableWithinAt
      · exact hcont.2.2.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun y => p ((x,t),y)) (Set.Icc 0 1) :=
      (contDiffOn_succ_iff_derivWithin uniqueDiffOn_Icc_zero_one).mpr
        ⟨fun y hy => hc.2 x t ht y hy, by norm_num, hdf⟩
    exact h2

lemma regular_anchor_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ p' ((x,t),y) ∧ p' ((x,t),y) ≤ u := by
  classical
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hgood := pointwise_anchor_bounds μX p l u CX CY₁ CY₂ hb hd hmixed
  obtain ⟨s,hs,hsAE,hsub⟩ := measurable_good_subset μX _ hgood
  obtain ⟨x0,hx0⟩ := hsAE.exists
  let ρ : X → X := s.piecewise id (fun _ => x0)
  have hρ : Measurable ρ := measurable_id.piecewise hs measurable_const
  have hr (x : X) : ρ x ∈ s := by
    by_cases hx : x ∈ s
    · simpa only [ρ,Set.piecewise,if_pos hx,Function.id_def] using hx
    · simpa only [ρ,Set.piecewise,if_neg hx] using hx0
  let p' : (X × ℝ) × ℝ → ℝ := fun o => p ((ρ o.1.1,o.1.2),o.2)
  have hp'm : Measurable p' := hp.1.comp
    (((hρ.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)
  have hρeq : ρ =ᵐ[μX] id := by
    filter_upwards [hsAE] with x hx
    simp only [ρ,Set.piecewise,if_pos hx]
  have heq : p' =ᵐ[(μX.prod intervalReference).prod intervalReference] p := by
    have hh := ((Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).comp
      (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference))).ae_eq hρeq
    filter_upwards [hh] with o ho
    change ρ o.1.1 = o.1.1 at ho
    change p ((ρ o.1.1,o.1.2),o.2) = p o
    rw [ho]
  refine ⟨p', ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hp'm,?_,?_⟩
    · filter_upwards [heq,hp.2.1] with o ho hn
      rw [ho]
      exact hn
    · exact (withDensity_congr_ae (heq.mono fun _ h => congrArg ENNReal.ofReal h)).trans hp.2.2
  · intro x
    have hh := smooth_sections p hc hmixed (ρ x)
    refine ⟨?_,?_,?_⟩
    · simpa only [p'] using hh.1
    · simpa only [p'] using hh.2
    · intro t ht y hy
      have hg := hsub (ρ x) (hr x) t ht y hy
      dsimp only [p']
      rw [show 2 * (CX / 2) = CX by ring, show 2 * (CY₁ / 2) = CY₁ by ring,
        show 2 * (CY₂ / 2) = CY₂ by ring]
      refine ⟨?_,?_,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2⟩
      · linarith [hb.1,hg.1]
      · linarith [hb.2.1,hg.2.1]
  · constructor
    · intro x y hy t ht
      simpa only [p'] using hc.1 (ρ x) y hy t ht
    · intro x t ht y hy
      simpa only [p'] using hc.2 (ρ x) t ht y hy
  · intro a b
    obtain ⟨C,hC⟩ := hmixed a b
    refine ⟨C,fun x => ?_⟩
    simpa only [p'] using hC (ρ x)
  · intro x t y ht hy
    exact ⟨(hsub (ρ x) (hr x) t ht y hy).1,(hsub (ρ x) (hr x) t ht y hy).2.1⟩

end Papers.GeneralFunctional.RevisedEqd.EqdAnchorComponents

end

section
-- Source: SuppliedEqdQuantileComponents.lean
set_option autoImplicit false

open MeasureTheory

namespace Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

open Papers.GeneralFunctional.SuppliedEqdQuantileComponents

lemma supplied_density_quantile_bound {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ)
    (hl : 0 < l) (hu : 0 < u) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 →
      l*q/(2*u) ≤ eqdQuantileRaw p q (x,t) ∧
        eqdQuantileRaw p q (x,t) ≤ 1-l*(1-q)/(2*u) := by
  intro x t ht
  have hContinuous : ContinuousOn (fun y => p ((x,t),y)) (Set.Icc (0 : ℝ) 1) :=
    fun y hy => (hc.2 x t ht y hy).continuousWithinAt
  simpa only [eqdQuantileRaw,eqdMarginal] using
    EqdAnchorComponents.positive_density_quantile_bounds hContinuous l u hl hu
      (fun y hy => hPointwise x t y ht hy) q hq

end Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

open Papers.GeneralFunctional.SuppliedEqdQuantileComponents

lemma supplied_density_quantile_coordinate_derivative {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t,t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw p q (x,t)
      let dg := -(∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq) +
        q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t)/p ((x,t),yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) dg (Set.Icc 0 1) t := by
  obtain ⟨C,hC,hDx⟩ := supplied_treatment_derivative_envelope p hm
  intro x t ht
  let f : ℝ × ℝ → ℝ := fun z => p ((x,z.1),z.2)
  have hF := (EqdAnchorComponents.mixed_basic_continuity p hm x).1
  have hImplicit := EqdImplicitComponents.density_quantile_derivative f hF
    (EqdAnchorComponents.smooth_sections p hc hm x).1 l C hl hC
    (fun s hs y hy => (hPointwise x s y hs hy).1) (hDx x) q hq
  have h := (hImplicit t ht).1
  let yq := eqdQuantileRaw p q (x,t)
  let A := ∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let B := ∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((x,s),y)) (Set.Icc 0 1) t
  let D := p ((x,t),yq)
  change HasDerivWithinAt (fun s => eqdQuantileRaw p q (x,s)) ((q*B-A)/D) (Set.Icc 0 1) t at h
  have hAlg : (q*B-A)/D = -A/D+q*B/D := by ring
  rw [hAlg] at h
  exact h

lemma supplied_quantile_derivative_essential_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hPointwise : Assumptions.Bk8 p l u) :
    eLpNorm (fun z : X × ℝ => derivWithin (fun s => eqdQuantileRaw p q (z.1,s))
      (Set.Icc 0 1) z.2) ⊤ (μX.prod intervalReference) ≤ ENNReal.ofReal (2*CX/l) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hOuter := supplied_treatment_budget_on_ae_fibres μX p CX CY₁ CY₂ hm hd
  have hPulled := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hOuter
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have hPhysical := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have hBound : ∀ᵐ z : X × ℝ ∂μX.prod intervalReference,
      ‖derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2‖ ≤ 2*CX/l := by
    filter_upwards [hPulled,hPhysical] with z hz ht
    let f : ℝ × ℝ → ℝ := fun ty => p ((z.1,ty.1),ty.2)
    have hImplicit := EqdImplicitComponents.density_quantile_derivative f
      (EqdAnchorComponents.mixed_basic_continuity p hm z.1).1
      (EqdAnchorComponents.smooth_sections p hc hm z.1).1 l CX hl hd.1.le
      (fun t htt y hy => (hPointwise z.1 t y htt hy).1) hz q hq
    let yq := eqdQuantileRaw p q (z.1,z.2)
    let D := (q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2)-
      (∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2))/p ((z.1,z.2),yq)
    have hWithin : HasDerivWithinAt (fun s => eqdQuantileRaw p q (z.1,s)) D (Set.Icc 0 1) z.2 :=
      (hImplicit z.2 ht).1
    have hD : |D| ≤ 2*CX/l := (hImplicit z.2 ht).2
    rw [Real.norm_eq_abs,hWithin.derivWithin (uniqueDiffOn_Icc_zero_one _ ht)]
    exact hD
  simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ENNReal)) hBound)

lemma supplied_quantile_derivative_reading {X : Type*} [MeasurableSpace X]
    (p : (X × ℝ) × ℝ → ℝ) (l u q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hPointwise : Assumptions.Bk8 p l u) :
    Assumptions.NewPin62 (eqdQuantileRaw p q)
      (fun z => derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2) := by
  intro x t ht
  have h := supplied_density_quantile_coordinate_derivative p l u q hl hq hc hm hPointwise x t ht
  have hWithin := h.congr_deriv (h.derivWithin (uniqueDiffOn_Icc_zero_one t ht)).symm
  refine ⟨hWithin,?_⟩
  intro hInt
  exact hWithin.hasDerivAt (Icc_mem_nhds hInt.1 hInt.2)

lemma supplied_quantile_derivative_bound_under_dominated_measure {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX] (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hl : 0 < l) (hq : 0 < q ∧ q < 1)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hm : Assumptions.EqdDensityMixedDerivatives p)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hPointwise : Assumptions.Bk8 p l u)
    (ν : Measure (X × ℝ)) (hν : ν ≪ μX.prod intervalReference) :
    eLpNorm (fun z : X × ℝ => derivWithin (fun s => eqdQuantileRaw p q (z.1,s))
      (Set.Icc 0 1) z.2) ⊤ ν ≤ ENNReal.ofReal (2*CX/l) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  have hOuter := supplied_treatment_budget_on_ae_fibres μX p CX CY₁ CY₂ hm hd
  have hPulled := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hOuter
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have hPhysical := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have hBound : ∀ᵐ z : X × ℝ ∂μX.prod intervalReference,
      ‖derivWithin (fun s => eqdQuantileRaw p q (z.1,s)) (Set.Icc 0 1) z.2‖ ≤ 2*CX/l := by
    filter_upwards [hPulled,hPhysical] with z hz ht
    let f : ℝ × ℝ → ℝ := fun ty => p ((z.1,ty.1),ty.2)
    have hImplicit := EqdImplicitComponents.density_quantile_derivative f
      (EqdAnchorComponents.mixed_basic_continuity p hm z.1).1
      (EqdAnchorComponents.smooth_sections p hc hm z.1).1 l CX hl hd.1.le
      (fun t htt y hy => (hPointwise z.1 t y htt hy).1) hz q hq
    let yq := eqdQuantileRaw p q (z.1,z.2)
    let D := (q*(∫ y in (0 : ℝ)..1,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2)-
      (∫ y in (0 : ℝ)..yq,derivWithin (fun s => p ((z.1,s),y)) (Set.Icc 0 1) z.2))/p ((z.1,z.2),yq)
    have hWithin : HasDerivWithinAt (fun s => eqdQuantileRaw p q (z.1,s)) D (Set.Icc 0 1) z.2 :=
      (hImplicit z.2 ht).1
    have hD : |D| ≤ 2*CX/l := (hImplicit z.2 ht).2
    rw [Real.norm_eq_abs,hWithin.derivWithin (uniqueDiffOn_Icc_zero_one _ ht)]
    exact hD
  simpa using (eLpNorm_le_of_ae_bound (p := (⊤ : ENNReal)) (hBound.filter_mono hν.ae_le))

end Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

set_option autoImplicit false

open MeasureTheory

namespace Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

open Papers.GeneralFunctional.SuppliedEqdQuantileComponents

end Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

namespace Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

open Papers.GeneralFunctional.SuppliedEqdQuantileComponents

open MeasureTheory

open scoped ENNReal NNReal Topology

end Papers.GeneralFunctional.RevisedEqd.SuppliedEqdQuantileComponents

end

section
-- Source: Helpers/EQDQuantile.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd

open Papers.GeneralFunctional

variable {X : Type*} [MeasurableSpace X]

noncomputable def eqdAnchorDensity (μX : Measure X)
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (l u CX CY₁ CY₂ : ℝ) :=
  applicationDensity ((μX.prod intervalReference).prod intervalReference)
    (fun p => EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p ∧
      Assumptions.EqdDensityDifferentiability p ∧
      Assumptions.EqdDensityMixedDerivatives p ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ p ((x, t), y) ∧ p ((x, t), y) ≤ u) P

set_option linter.unusedVariables false in
lemma eqdAnchorDensity_represents (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P
      (eqdAnchorDensity μX P l u CX CY₁ CY₂) := by
  have : SigmaFinite intervalReference := by dsimp only [intervalReference]; infer_instance
  exact ApplicationDensityComponents.application_density_represents _ _ P p hp

lemma eqdAnchorDensity_regular (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) pa ∧
      Assumptions.EqdDensityDifferentiability pa ∧ Assumptions.EqdDensityMixedDerivatives pa ∧
      ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        l ≤ pa ((x,t),y) ∧ pa ((x,t),y) ≤ u := by
  classical
  let μ := (μX.prod intervalReference).prod intervalReference
  let R := fun p : (X × ℝ) × ℝ → ℝ => EqdSmoothDomain l u (CX / 2) (CY₁ / 2) (CY₂ / 2) p ∧
    Assumptions.EqdDensityDifferentiability p ∧ Assumptions.EqdDensityMixedDerivatives p ∧
    ∀ x t y, t ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u
  obtain ⟨p',hp',hreg⟩ := EqdAnchorComponents.regular_anchor_exists μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hex : ∃ p', RepresentsDensity μ P p' ∧ R p' := ⟨p',hp',hreg⟩
  change R (applicationDensity μ R P)
  rw [applicationDensity,dif_pos hex]
  exact (Classical.choose_spec hex).2

lemma eqdAnchorDensity_readings (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Assumptions.Bk8 pa l u ∧ Assumptions.Bk9 pa l u ∧
      Assumptions.NewPin61 pa q ∧ Assumptions.EqdMixedSectionContinuity pa := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  refine ⟨hB,hB,?_,EqdAnchorComponents.mixed_continuity pa hmpa⟩
  intro x t ht
  have hf := (hs x).2.1 t ht
  have hpos : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < pa ((x,t),y) :=
    fun y hy => hb.1.trans_le (hB x t y ht hy).1
  simpa only [eqdQuantileRaw,eqdMarginal] using EqdAnchorComponents.positive_density_quantile_root hf.continuousOn hpos q hq

lemma eqdPhysicalPresentation_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧
      Assumptions.EqdDensityMixedDerivatives p' ∧ Assumptions.Bk8 p' l u ∧
      EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p' ∧
      Assumptions.EqdDensityDerivativeBudgets μX p' CX CY₁ CY₂ := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpA := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  obtain ⟨hs,hcA,hmA,hBox⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  refine ⟨pa,hpA,hcA,hmA,hBox,hs,hd.1,hd.2.1,hd.2.2.1,?_⟩
  have hTime : ∀ᵐ t ∂intervalReference,t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [intervalReference]
    exact ae_restrict_mem measurableSet_Icc
  have ht := (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hTime
  have ht3 := (Measure.quasiMeasurePreserving_fst (μ := μX.prod intervalReference) (ν := intervalReference)).ae ht
  have hy3 := (Measure.quasiMeasurePreserving_snd (μ := μX.prod intervalReference) (ν := intervalReference)).ae hTime
  filter_upwards [ht3,hy3] with o hT hY
  have hj := (hs o.1.1).2.2 o.1.2 hT o.2 hY
  have hX := hj.2.2.1
  have hY' := hj.2.2.2.1
  have hYY := hj.2.2.2.2
  simpa only [show 2*(CX/2)=CX by ring,show 2*(CY₁/2)=CY₁ by ring,show 2*(CY₂/2)=CY₂ by ring] using
    (show |derivWithin (fun t => pa ((o.1.1,t),o.2)) (Set.Icc 0 1) o.1.2| ≤ 2*(CX/2) ∧
      |derivWithin (fun y => pa (o.1,y)) (Set.Icc 0 1) o.2| ≤ 2*(CY₁/2) ∧
      |derivWithin (fun y => derivWithin (fun v => pa (o.1,v)) (Set.Icc 0 1) y) (Set.Icc 0 1) o.2| ≤ 2*(CY₂/2)
      from ⟨hX,hY',hYY⟩)

lemma eqdCertifiedPresentation_exists {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hm : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ p' : (X × ℝ) × ℝ → ℝ,
      RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p' ∧
      Assumptions.EqdDensityDifferentiability p' ∧ Assumptions.EqdDensityMixedDerivatives p' ∧
      Assumptions.Bk8 p' l u ∧ EqdSmoothDomain l u (CX/2) (CY₁/2) (CY₂/2) p' ∧
      Assumptions.EqdDensityDerivativeBudgets μX p' CX CY₁ CY₂ ∧
      ∀ q : ℝ,eqdQuantileRaw p q =ᵐ[μX.prod intervalReference] eqdQuantileRaw p' q := by
  obtain ⟨pr,hpr,hcr,hmr,hbr,hsr,hdr⟩ := eqdPhysicalPresentation_exists μX P p l u CX CY₁ CY₂ hp hc hb hd hm
  refine ⟨pr,hpr,hcr,hmr,hbr,hsr,hdr,?_⟩
  intro q
  exact SuppliedEqdQuantileComponents.same_law_quantile_class μX P p pr q hp hpr

variable (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)

include hq hp hc hb hd hmixed

lemma EqdGammaBoundRegularAnchor :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      l * q / (2 * u) ≤ eqdQuantileRaw pa q (x, t) ∧
        eqdQuantileRaw pa q (x, t) ≤ 1 - l * (1 - q) / (2 * u) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  simpa only [eqdQuantileRaw,eqdMarginal] using EqdAnchorComponents.positive_density_quantile_bounds
    ((hs x).2.1 t ht).continuousOn l u hb.1 hb.2.1 (fun y hy => hB x t y ht hy) q hq

lemma EqdGammaX1DerivativeRegularAnchor :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      let yq := eqdQuantileRaw pa q (x, t)
      let dg := -(∫ y in (0 : ℝ)..yq,
        derivWithin (fun s => pa ((x, s), y)) (Set.Icc 0 1) t) / pa ((x, t), yq) +
        q * (∫ y in (0 : ℝ)..1,
          derivWithin (fun s => pa ((x, s), y)) (Set.Icc 0 1) t) / pa ((x, t), yq)
      HasDerivWithinAt (fun s => eqdQuantileRaw pa q (x, s)) dg (Set.Icc 0 1) t ∧
        |dg| ≤ 2 * CX / l := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  let f : ℝ × ℝ → ℝ := fun z => pa ((x,z.1),z.2)
  have hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    (EqdAnchorComponents.mixed_basic_continuity pa hmpa x).1
  have hDx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => f (v,y)) (Set.Icc 0 1) s| ≤ CX := by
    intro s hst y hy
    dsimp only [f]
    have hh := ((hs x).2.2 s hst y hy).2.2.1
    simpa only [show 2 * (CX / 2) = CX by ring] using hh
  have hh := EqdImplicitComponents.density_quantile_derivative f hf (hs x).1 l CX hb.1 hd.1.le
    (fun s hst y hy => (hB x s y hst hy).1) hDx q hq
  have H := hh t ht
  let A := ∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), derivWithin (fun s => pa ((x,s),y)) (Set.Icc 0 1) t
  let B := ∫ y in (0 : ℝ)..1, derivWithin (fun s => pa ((x,s),y)) (Set.Icc 0 1) t
  let D := pa ((x,t),eqdQuantileRaw pa q (x,t))
  change HasDerivWithinAt (fun s => eqdQuantileRaw pa q (x,s)) ((q * B - A) / D) (Set.Icc 0 1) t ∧
    |(q * B - A) / D| ≤ 2 * CX / l at H
  have hAlg : (q * B - A) / D = -A / D + q * B / D := by ring
  rw [hAlg] at H
  exact H

set_option linter.unusedSectionVars false in
lemma eqdGammaX1Derivative_reading (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Assumptions.NewPin62 (eqdQuantileRaw pa q)
      (fun z => derivWithin (fun t => eqdQuantileRaw pa q (z.1, t)) (Set.Icc 0 1) z.2) := by
  dsimp only
  intro x t ht
  have H := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
  have hvalue := H.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  refine ⟨?_,?_⟩
  · dsimp only
    rw [hvalue]
    exact H.1
  · intro htin
    dsimp only
    rw [hvalue]
    exact H.1.hasDerivAt (Icc_mem_nhds htin.1 htin.2)

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
lemma EqdGammaBound (hPointwise : Assumptions.Bk8 p l u) :
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      l * q / (2 * u) ≤ eqdQuantileRaw p q (x, t) ∧
        eqdQuantileRaw p q (x, t) ≤ 1 - l * (1 - q) / (2 * u)  := by
  exact SuppliedEqdQuantileComponents.supplied_density_quantile_bound p l u q hb.1 hb.2.1 hq hc hPointwise

end Papers.GeneralFunctional.RevisedEqd

end
