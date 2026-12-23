module
public import Papers.GeneralFunctional.EqdInvariantMeasurableComponents
public import Papers.GeneralFunctional.EqdInvariantExtensionComponents
public import Papers.GeneralFunctional.EqdInvariantBoundsComponents
public import Papers.GeneralFunctional.EqdTreatmentComponents
public import Papers.GeneralFunctional.EqdLambdaBoundsComponents
public import Papers.GeneralFunctional.EqdExponentialComponents
public import Papers.GeneralFunctional.EqdSmoothDirectionComponents
public import Papers.GeneralFunctional.T24
public import Papers.GeneralFunctional.RevisedEqdAnchor

@[expose] public section

section
-- Source: EqdInvariantMeasurableComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdInvariantMeasurableComponents

open Papers.GeneralFunctional.EqdInvariantMeasurableComponents

lemma measurable_anchor_quantile {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    Measurable (fun z : X × Set.Icc (0 : ℝ) 1 =>
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (z.1,z.2)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpa : Measurable pa := (eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed).1
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => pa ((z.1.1,z.1.2),z.2)
  have hmap : Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => ((z.1.1,(z.1.2 : ℝ)),z.2)) :=
    (measurable_fst.fst.prodMk (measurable_subtype_coe.comp measurable_fst.snd)).prodMk measurable_snd
  have hfm : Measurable f := hpa.comp hmap
  have hfc (z : X × Set.Icc (0 : ℝ) 1) : ContinuousOn (fun y => f (z,y)) (Set.Icc (0 : ℝ) 1) :=
    ((hs z.1).2.1 z.2 z.2.property).continuousOn
  have hfl : ∀ z y, y ∈ Set.Icc (0 : ℝ) 1 → l ≤ f (z,y) :=
    fun z y hy => (hB z.1 z.2 y z.2.property hy).1
  exact measurable_conditional_quantile f hfm hfc l q hb.1 hfl hq

lemma anchor_quantile_common_band {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      4 * r ≤ eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ∧
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ≤ 1 - 4 * r := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let γ := fun z : X × Set.Icc (0 : ℝ) 1 => eqdQuantileRaw pa q (z.1,z.2)
  have hbound (z : X × Set.Icc (0 : ℝ) 1) := EqdGammaBoundRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed z.1 z.2 z.2.property
  obtain ⟨r,hr,hsmall,hBand⟩ := uniform_quantile_band l u q hb.1 hb.2.1 hq γ hbound
  refine ⟨r,hr,hsmall,?_⟩
  intro x t ht
  exact hBand (x,⟨t,ht⟩)

lemma normalized_anchor_sections {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      unitIntervalDensity (fun y => pa ((x,t),y) / eqdMarginal pa (x,t)) ∧
      ContDiffOn ℝ 3 (fun y => pa ((x,t),y) / eqdMarginal pa (x,t)) (Set.Icc 0 1) ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, l / u ≤ pa ((x,t),y) / eqdMarginal pa (x,t) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  dsimp only
  intro x t ht
  exact normalized_section_density (fun y => pa ((x,t),y)) (mixed_y_C3 pa hmpa x t ht) l u hb.1
    (fun y hy => hB x t y ht hy)

lemma measurable_normalized_anchor {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ : ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  have hpa : Measurable pa := (eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed).1
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => pa ((z.1.1,z.1.2),z.2)
  have hmap : Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ => ((z.1.1,(z.1.2 : ℝ)),z.2)) :=
    (measurable_fst.fst.prodMk (measurable_subtype_coe.comp measurable_fst.snd)).prodMk measurable_snd
  exact measurable_normalized_density f (hpa.comp hmap)

lemma measurable_anchor_exp_delta {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let f := fun (z : X × Set.Icc (0 : ℝ) 1) y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2)
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ =>
      (Definitions.AlphaInvariantDelta (f z.1) (eqdQuantileRaw pa q (z.1.1,z.1.2))).1 z.2) ∧
    Measurable (fun z : (X × Set.Icc (0 : ℝ) 1) × ℝ =>
      (Definitions.AlphaInvariantDelta (f z.1) (eqdQuantileRaw pa q (z.1.1,z.1.2))).2 z.2) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ :=
    fun z => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)
  let Γ := fun z : X × Set.Icc (0 : ℝ) 1 => eqdQuantileRaw pa q (z.1,z.2)
  have hf : Measurable f := measurable_normalized_anchor μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hΓ : Measurable Γ := measurable_anchor_quantile μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hC : ∀ z : X × Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 3 (fun y => f (z,y)) (Set.Icc (0 : ℝ) 1) :=
    fun z => (normalized_anchor_sections μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed z.1 z.2 z.2.property).2.1
  obtain ⟨r,hr,hsmall,hBand⟩ := anchor_quantile_common_band μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hΓBand (z : X × Set.Icc (0 : ℝ) 1) : Γ z ∈ Set.Icc r (1 - r) := by
    have hh := hBand z.1 z.2 z.2.property
    constructor <;> linarith [hh.1,hh.2]
  exact measurable_exp_delta f hf Γ hΓ hC r (1 - r) hr (by linarith) hΓBand

end Papers.GeneralFunctional.RevisedEqd.EqdInvariantMeasurableComponents

end

section
-- Source: EqdInvariantExtensionComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdInvariantExtensionComponents

open Papers.GeneralFunctional.EqdInvariantExtensionComponents

lemma measurable_anchor_extension {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧
      ∃ bar : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ, Measurable bar ∧
        ∀ z : X × Set.Icc (0 : ℝ) 1,
          Assumptions.AlphaInvariantExtension
            (fun y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2))
            (fun y => bar (z,y)) (eqdQuantileRaw pa q (z.1,z.2)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (z.1,z.2), bar (z,y)) = 1 := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ :=
    fun z => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)
  let γ : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => eqdQuantileRaw pa q (z.1,z.2)
  have hf : Measurable f := EqdInvariantMeasurableComponents.measurable_normalized_anchor
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hγ : Measurable γ := EqdInvariantMeasurableComponents.measurable_anchor_quantile
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hDensity (z : X × Set.Icc (0 : ℝ) 1) :
      Assumptions.AlphaInvariantDensity (fun y => f (z,y)) (l/u) := by
    have hh := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed z.1 z.2 z.2.property
    exact ⟨hh.1,hh.2.1,div_pos hb.1 hb.2.1,hh.2.2⟩
  have hγEq (z : X × Set.Icc (0 : ℝ) 1) :
      Definitions.UnivariateQuantile (fun y => f (z,y)) q (hDensity z).1 hq = γ z :=
    EqdInvariantMeasurableComponents.normalized_quantile_eq pa (z.1,z.2) q (hDensity z).1 hq
  obtain ⟨r,hr,hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨r,hr,hsmall,?_⟩
  exact measurable_extension_family f hf q (l/u) r hq hr hsmall hDensity γ hγ hγEq
    (fun z => hBand z.1 z.2 z.2.property)

end Papers.GeneralFunctional.RevisedEqd.EqdInvariantExtensionComponents

end

section
-- Source: EqdInvariantBoundsComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdInvariantBoundsComponents

open Papers.GeneralFunctional.EqdInvariantBoundsComponents

lemma normalized_anchor_formula_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let K := (CY₁ / l) / (l / u)
    0 ≤ K ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      let f := fun y => pa ((x,t),y) / eqdMarginal pa (x,t)
      let γ := eqdQuantileRaw pa q (x,t)
      |Definitions.AlphaInvariantLambda f γ y| ≤ K ∧
      |(Definitions.AlphaInvariantDelta f γ).1 y| ≤ Real.exp K ∧
      |(Definitions.AlphaInvariantDelta f γ).2 y| ≤ K * Real.exp K := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let K := (CY₁/l)/(l/u)
  have hK : 0 ≤ K := le_of_lt (div_pos (div_pos hd.2.1 hb.1) (div_pos hb.1 hb.2.1))
  refine ⟨hK,?_⟩
  obtain ⟨hs,_hcpa,_hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  intro x t ht
  let f : ℝ → ℝ := fun y => pa ((x,t),y) / eqdMarginal pa (x,t)
  let γ := eqdQuantileRaw pa q (x,t)
  have hf := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  have hmarg : l ≤ eqdMarginal pa (x,t) ∧ eqdMarginal pa (x,t) ≤ u :=
    section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hmpos : 0 < eqdMarginal pa (x,t) := hb.1.trans_le hmarg.1
  have hγ01 : γ ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hder (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |deriv f y| ≤ CY₁/l := by
    have hwithin : |derivWithin (fun v => pa ((x,t),v)) (Set.Icc (0 : ℝ) 1) y| ≤ CY₁ := by
      have hh := ((hs x).2.2 t ht y hy).2.2.2.1
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hh
    have hraw := deriv_abs_bound_of_within (fun v => pa ((x,t),v)) (Set.Icc (0 : ℝ) 1)
      y CY₁ (uniqueDiffOn_Icc_zero_one y hy) hd.2.1.le hwithin
    dsimp only [f]
    rw [deriv_div_const,abs_div,abs_of_pos hmpos]
    exact (div_le_div_of_nonneg_right hraw hmpos.le).trans
      (div_le_div_of_nonneg_left hd.2.1.le hb.1 hmarg.1)
  have hlam (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |Definitions.AlphaInvariantLambda f γ y| ≤ K :=
    lambda_abs_bound f γ y (l/u) (CY₁/l) (hf.2.1.of_le (by norm_num)) hγ01 hy
      (div_pos hb.1 hb.2.1) hf.2.2 hder
  intro y hy
  exact ⟨hlam y hy,exp_delta_abs_bound f γ y K hγ01 hy hK hlam⟩

open EqdInvariantExtensionComponents

lemma bounded_measurable_anchor_extension {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ bar : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ, Measurable bar ∧
        ∀ z : X × Set.Icc (0 : ℝ) 1,
          Assumptions.AlphaInvariantExtension
            (fun y => pa ((z.1,z.2),y) / eqdMarginal pa (z.1,z.2))
            (fun y => bar (z,y)) (eqdQuantileRaw pa q (z.1,z.2)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (z.1,z.2), bar (z,y)) = 1 ∧
          ∀ y, |bar (z,y)| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let f : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ :=
    fun z => pa ((z.1.1,z.1.2),z.2) / eqdMarginal pa (z.1.1,z.1.2)
  let γ : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => eqdQuantileRaw pa q (z.1,z.2)
  have hf : Measurable f := EqdInvariantMeasurableComponents.measurable_normalized_anchor
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hγ : Measurable γ := EqdInvariantMeasurableComponents.measurable_anchor_quantile
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hDensity (z : X × Set.Icc (0 : ℝ) 1) :
      Assumptions.AlphaInvariantDensity (fun y => f (z,y)) (l/u) := by
    have hh := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed z.1 z.2 z.2.property
    exact ⟨hh.1,hh.2.1,div_pos hb.1 hb.2.1,hh.2.2⟩
  have hγEq (z : X × Set.Icc (0 : ℝ) 1) :
      Definitions.UnivariateQuantile (fun y => f (z,y)) q (hDensity z).1 hq = γ z :=
    EqdInvariantMeasurableComponents.normalized_quantile_eq pa (z.1,z.2) q (hDensity z).1 hq
  obtain ⟨r,hr,hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨r,hr,hsmall,?_⟩
  let K := (CY₁/l)/(l/u)
  have hBounds := normalized_anchor_formula_bounds μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  exact bounded_measurable_extension_family f hf q (l/u) r hq hr hsmall hDensity γ hγ hγEq
    (fun z => hBand z.1 z.2 z.2.property) (Real.exp K) (K*Real.exp K)
    (Real.exp_pos K).le (mul_nonneg hBounds.1 (Real.exp_pos K).le)
    (fun z y hy => (hBounds.2 z.1 z.2 z.2.property y hy).2)

lemma anchor_integrable_direction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        ContDiffOn ℝ 2 (fun y => h ((x,t),y)) (Set.Icc 0 1) ∧
        (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), h ((x,t),y)) = eqdMarginal pa (x,t) ∧
        0 < eqdMarginal pa (x,t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let ν := (μX.prod intervalReference).prod intervalReference
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨r,_hr,_hsmall,C,hC,bar,hbar,hExt⟩ := bounded_measurable_anchor_extension
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hs,_hcpa,_hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hmarg : Measurable (eqdMarginal pa) :=
    WeakIntervalComponents.measurable_interval_integral pa hpa.1 (fun _ => 0) (fun _ => 1)
      measurable_const measurable_const (fun _ => by norm_num)
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hclamp : Measurable clamp := continuous_projIcc.measurable
  let zmap : X × ℝ → X × Set.Icc (0 : ℝ) 1 := fun z => (z.1,clamp z.2)
  have hzmap : Measurable zmap := measurable_fst.prodMk (hclamp.comp measurable_snd)
  let rawmap : X × ℝ → X × ℝ := fun z => (z.1,clamp z.2)
  have hrawmap : Measurable rawmap := measurable_fst.prodMk ((measurable_subtype_coe.comp hclamp).comp measurable_snd)
  let h : (X × ℝ) × ℝ → ℝ := fun o => eqdMarginal pa (rawmap o.1) * bar (zmap o.1,o.2)
  have hmeas : Measurable h := ((hmarg.comp hrawmap).comp measurable_fst).mul
    (hbar.comp ((hzmap.comp measurable_fst).prodMk measurable_snd))
  have hmBounds (z : X × ℝ) : l ≤ eqdMarginal pa (rawmap z) ∧ eqdMarginal pa (rawmap z) ≤ u :=
    section_marginal_bounds _ l u ((hs z.1).2.1 (clamp z.2) (clamp z.2).property).continuousOn
      (hB z.1 (clamp z.2) · (clamp z.2).property ·)
  have hbound (o : (X × ℝ) × ℝ) : |h o| ≤ u*C := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (hb.1.trans_le (hmBounds o.1).1)]
    exact mul_le_mul (hmBounds o.1).2 ((hExt (zmap o.1)).2.2 o.2) (abs_nonneg _) hb.2.1.le
  have hint : Integrable h ν := (integrable_const (u*C)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun o => by simpa only [Real.norm_eq_abs] using hbound o))
  have hnorm : eLpNorm h ⊤ ν ≤ ENNReal.ofReal (u*C) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun o => by simpa only [Real.norm_eq_abs] using hbound o))
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fun y => h ((x,t),y)) = (fun y => eqdMarginal pa (x,t) * bar ((x,⟨t,ht⟩),y)) := by
    funext y
    simp only [h,rawmap,zmap,clamp,Set.projIcc_of_mem _ ht]
  refine ⟨ν.withDensityᵥ h,h,hmeas,hint,rfl,hnorm.trans_lt ENNReal.ofReal_lt_top,?_,?_⟩
  · intro x t ht
    rw [hOn x t ht]
    have hext := hExt (x,⟨t,ht⟩)
    refine ⟨contDiffOn_const.mul hext.1.1,?_⟩
    rw [intervalIntegral.integral_const_mul,hext.1.2.2.2,mul_zero]
  · intro x t ht
    rw [hOn x t ht]
    have hext := hExt (x,⟨t,ht⟩)
    refine ⟨?_,?_⟩
    · rw [intervalIntegral.integral_const_mul,hext.2.1,mul_one]
    · have hbnd := section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
      exact hb.1.trans_le hbnd.1

end Papers.GeneralFunctional.RevisedEqd.EqdInvariantBoundsComponents

end

section
-- Source: EqdTreatmentComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdTreatmentComponents

open Papers.GeneralFunctional.EqdTreatmentComponents

lemma anchor_quantile_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x, ContDiffOn ℝ 1 (fun t => eqdQuantileRaw pa q (x,t)) (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  change ∀ x, ContDiffOn ℝ 1 (fun t => eqdQuantileRaw pa q (x,t)) (Set.Icc (0 : ℝ) 1)
  intro x
  have hCont := EqdAnchorComponents.mixed_basic_continuity pa hmpa x
  have hγ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : eqdQuantileRaw pa q (x,t) ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  exact implicit_quantile_C1 (fun z => pa ((x,z.1),z.2))
    (fun z => derivWithin (fun s => pa ((x,s),z.2)) (Set.Icc 0 1) z.1)
    (fun t => eqdQuantileRaw pa q (x,t)) q hCont.1 hCont.2.1 hγ
    (fun t ht => hb.1.trans_le (hB x t _ ht (hγ t ht)).1)
    (fun t ht => (EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht).1)

lemma anchor_mixed_at_quantile_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x, ContDiffOn ℝ 1
      (fun t => iteratedDerivWithin n (fun y => pa ((x,t),y)) (Set.Icc 0 1) (eqdQuantileRaw pa q (x,t)))
      (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,_hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  change ∀ x, ContDiffOn ℝ 1
    (fun t => iteratedDerivWithin n (fun y => pa ((x,t),y)) (Set.Icc 0 1) (eqdQuantileRaw pa q (x,t)))
    (Set.Icc (0 : ℝ) 1)
  intro x
  apply mixed_moving_section_C1 pa hmpa x n hn _
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x)
  intro t ht
  have hh := hBand x t ht
  constructor <;> linarith [hh.1,hh.2]

lemma anchor_mixed_at_quantile_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) (n : ℕ) (hn : n < 3) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      |derivWithin (fun v => iteratedDerivWithin n (fun y => pa ((x,v),y)) (Set.Icc 0 1)
        (eqdQuantileRaw pa q (x,v))) (Set.Icc 0 1) t| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨_hs,_hcpa,hmpa,_hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hK : 0 ≤ 2*CX/l := div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hγBound (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |derivWithin (fun v => eqdQuantileRaw pa q (x,v)) (Set.Icc 0 1) t| ≤ 2*CX/l := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  exact mixed_moving_section_uniform_bound pa hmpa n hn (fun x t => eqdQuantileRaw pa q (x,t))
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed) hγBand (2*CX/l) hK hγBound

lemma anchor_lambda_treatment_C1 {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ContDiffOn ℝ 1
      (fun t => Definitions.AlphaInvariantLambda
        (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t)) y)
      (Set.Icc (0 : ℝ) 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  dsimp only
  intro x y hy
  have hγBand (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hraw := mixed_lambda_treatment_C1 pa hmpa x _
    (anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x) hγBand y l hy hb.1
    (fun t ht v hv => (hB x t v ht hv).1)
  apply hraw.congr
  intro t ht
  have hmB := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
    ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  exact lambda_div_const _ _ _ _ (hb.1.trans_le hmB.1).ne'

end Papers.GeneralFunctional.RevisedEqd.EqdTreatmentComponents

end

section
-- Source: EqdLambdaBoundsComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdLambdaBoundsComponents

open Papers.GeneralFunctional.EqdLambdaBoundsComponents

lemma anchor_lambda_treatment_uniform_bound {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, y ∈ Set.Ioo (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (fun v => Definitions.AlphaInvariantLambda
        (fun z => pa ((x,v),z)/eqdMarginal pa (x,v)) (eqdQuantileRaw pa q (x,v)) y)
        (Set.Icc 0 1) t| ≤ C := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hγBound (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |derivWithin (fun v => eqdQuantileRaw pa q (x,v)) (Set.Icc 0 1) t| ≤ 2*CX/l := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  obtain ⟨C,hC,hRaw⟩ := mixed_lambda_treatment_uniform_bound pa hmpa
    (fun x t => eqdQuantileRaw pa q (x,t))
    (EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed)
    hγBand (2*CX/l) l u (div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le) hb.1 hγBound (fun x t ht y hy => hB x t y ht hy)
  refine ⟨C,hC,?_⟩
  intro x y hy t ht
  have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      Definitions.AlphaInvariantLambda (fun z => pa ((x,v),z)/eqdMarginal pa (x,v))
        (eqdQuantileRaw pa q (x,v)) y =
      Definitions.AlphaInvariantLambda (fun z => pa ((x,v),z)) (eqdQuantileRaw pa q (x,v)) y := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 v hv).continuousOn (hB x v · hv ·)
    exact EqdTreatmentComponents.lambda_div_const _ _ _ _ (hb.1.trans_le hm.1).ne'
  rw [derivWithin_congr hEq (hEq t ht)]
  exact hRaw x y hy t ht

lemma anchor_lambda_outcome_uniform_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      let L := Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
        (eqdQuantileRaw pa q (x,t))
      |deriv L y| ≤ C ∧ |deriv (deriv L) y| ≤ D := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      eqdQuantileRaw pa q (x,t) ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  obtain ⟨C,D,hC,hD,hRaw⟩ := mixed_lambda_outcome_uniform_bounds pa hmpa
    (fun x t => eqdQuantileRaw pa q (x,t)) hγBand l u hb.1 (fun x t ht y hy => hB x t y ht hy)
  refine ⟨C,D,hC,hD,?_⟩
  intro x t ht y hy
  have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
    ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hEq : Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
      (eqdQuantileRaw pa q (x,t)) =
      Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)) (eqdQuantileRaw pa q (x,t)) := by
    funext v
    exact EqdTreatmentComponents.lambda_div_const _ _ _ _ (hb.1.trans_le hm.1).ne'
  dsimp only
  rw [hEq]
  exact hRaw x t ht y hy

end Papers.GeneralFunctional.RevisedEqd.EqdLambdaBoundsComponents

end

section
-- Source: EqdExponentialComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdExponentialComponents

open Papers.GeneralFunctional.EqdExponentialComponents

lemma anchor_exp_treatment_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r CD Cd : ℝ, 0 < r ∧ r ≤ 1/16 ∧ 0 ≤ CD ∧ 0 ≤ Cd ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∀ x y, y ∈ Set.Icc (r/2) (1-r/2) →
        let D := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 y
        let d := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).2 y
        ContDiffOn ℝ 1 D (Set.Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 d (Set.Icc (0 : ℝ) 1) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin D (Set.Icc 0 1) t| ≤ CD ∧
            |derivWithin d (Set.Icc 0 1) t| ≤ Cd := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨r,hr,hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let γ := fun (x : X) t => eqdQuantileRaw pa q (x,t)
  have hγC := EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hγBand (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ x t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  let Kg := 2*CX/l
  have hKg : 0 ≤ Kg := div_nonneg (mul_nonneg (by norm_num) hd.1.le) hb.1.le
  have hγB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |derivWithin (γ x) (Set.Icc 0 1) t| ≤ Kg := by
    have hh := EqdGammaX1DerivativeRegularAnchor μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x t ht
    rw [hh.1.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact hh.2
  obtain ⟨C,hC,hCt⟩ := EqdLambdaBoundsComponents.mixed_lambda_treatment_uniform_bound pa hmpa γ hγC hγBand
    Kg l u hKg hb.1 hγB (fun x t ht y hy => hB x t y ht hy)
  let K := (CY₁/l)/(l/u)
  have hZeroBounds := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hK : 0 ≤ K := hZeroBounds.1
  have hmPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
    exact hb.1.trans_le hm.1
  have hFB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      |Definitions.AlphaInvariantLambda (fun v => pa ((x,t),v)) (γ x t) y| ≤ K := by
    have hh := (hZeroBounds.2 x t ht y hy).1
    rw [EqdTreatmentComponents.lambda_div_const _ _ _ _ (hmPos x t ht).ne'] at hh
    exact hh
  let CD := Real.exp K*(C+K*Kg)
  let Cd := (C+K*(C+K*Kg))*Real.exp K
  refine ⟨r,CD,Cd,hr,hsmall,by dsimp only [CD]; positivity,by dsimp only [Cd]; positivity,hBand,?_⟩
  intro x y hy
  let a := r/4
  let b := 1-r/4
  have hab : a < b := by dsimp only [a,b]; linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hY : y ∈ Set.Icc a b := by dsimp only [a,b]; constructor <;> linarith [hy.1,hy.2]
  have hΓ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ x t ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  let F := fun z : ℝ × ℝ => Definitions.AlphaInvariantLambda (fun v => pa ((x,z.1),v)) (γ x z.1) z.2
  let Ft := fun z : ℝ × ℝ => derivWithin (fun v => F (v,z.2)) (Set.Icc 0 1) z.1
  have hJoint := mixed_lambda_joint_regular pa hmpa x (γ x) (hγC x) (hγBand x) a b l ha hb1 hb.1
    (fun t ht v hv => (hB x t v ht hv).1)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) (hv : v ∈ Set.Icc a b) :
      HasDerivWithinAt (fun t => F (t,v)) (Ft (t,v)) (Set.Icc 0 1) t := by
    have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩
    exact ((EqdTreatmentComponents.mixed_lambda_treatment_C1 pa hmpa x (γ x) (hγC x) (hγBand x) v l hv01 hb.1
      (fun t ht z hz => (hB x t z ht hz).1)).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hReg := exponential_interval_regular F Ft a b hab hJoint.1 hJoint.2 hD (γ x) (hγC x) hΓ y hY
  have hBounds := exponential_interval_derivative_bounds F Ft a b hab ha.le hb1.le hJoint.1 hJoint.2 hD
    (γ x) (hγC x) hΓ K C Kg hK hC hKg
    (fun t ht v hv => hFB x t ht v ⟨ha.le.trans hv.1,hv.2.trans hb1.le⟩)
    (fun t ht v hv => hCt x v ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩ t ht) (hγB x) y hY
  have hEqD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ x t)).1 y =
        Real.exp (∫ u in γ x t..y, F (t,u)) := by
    rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos x t ht).ne']
    rfl
  have hEqd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ x t)).2 y =
        F (t,y)*Real.exp (∫ u in γ x t..y, F (t,u)) := by
    rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos x t ht).ne']
    rfl
  refine ⟨hReg.1.congr hEqD,hReg.2.1.congr hEqd,?_⟩
  intro t ht
  rw [derivWithin_congr hEqD (hEqD t ht),derivWithin_congr hEqd (hEqd t ht)]
  exact hBounds t ht

lemma anchor_delta_outcome_uniform_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      let d := (Definitions.AlphaInvariantDelta (fun v => pa ((x,t),v)/eqdMarginal pa (x,t))
        (eqdQuantileRaw pa q (x,t))).2
      |deriv d y| ≤ C ∧ |deriv (deriv d) y| ≤ Cd := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨K1,K2,hK1,hK2,hY⟩ := EqdLambdaBoundsComponents.anchor_lambda_outcome_uniform_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let K := (CY₁/l)/(l/u)
  have hK : 0 ≤ K := hZero.1
  let C := (K1+K^2)*Real.exp K
  let Cd := (K2+3*K*K1+K^3)*Real.exp K
  obtain ⟨r,hr,_hsmall,hBand⟩ := EqdInvariantMeasurableComponents.anchor_quantile_common_band
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  refine ⟨C,Cd,by dsimp only [C]; positivity,by dsimp only [Cd]; positivity,?_⟩
  intro x t ht y hy
  let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
  let a := eqdQuantileRaw pa q (x,t)
  let g := Definitions.AlphaInvariantLambda f a
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by
    have hh := hBand x t ht
    constructor <;> linarith [hh.1,hh.2]
  have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  let L := min a y/2
  let U := (1+max a y)/2
  have hMin : 0 < min a y := lt_min ha.1 hy.1
  have hMax : max a y < 1 := max_lt ha.2 hy.2
  have hL0 : 0 < L := by dsimp only [L]; positivity
  have hU1 : U < 1 := by dsimp only [U]; linarith
  have hLa : L < a := by dsimp only [L]; linarith [min_le_left a y]
  have hLy : L < y := by dsimp only [L]; linarith [min_le_right a y]
  have haU : a < U := by dsimp only [U]; linarith [le_max_left a y]
  have hyU : y < U := by dsimp only [U]; linarith [le_max_right a y]
  have hg : ContDiffOn ℝ 2 g (Set.Icc L U) :=
    UnivariateAverageComponents.removable_ratio_C2 f a L U (l/u) hN.2.1
      (div_pos hb.1 hb.2.1) hN.2.2 hL0 hLa haU hU1
  have hReg := exponential_product_outcome_derivatives g a L U (hLa.trans haU) ⟨hLa.le,haU.le⟩ hg y ⟨hLy,hyU⟩
  have hVal := hZero.2 x t ht y (Set.Ioo_subset_Icc_self hy)
  have hDer := hY x t ht y hy
  change |deriv (fun v => g v*Real.exp (∫ u in a..v, g u)) y| ≤ C ∧
    |deriv (deriv (fun v => g v*Real.exp (∫ u in a..v, g u))) y| ≤ Cd
  rw [hReg.1,hReg.2]
  exact exponential_product_outcome_bounds _ _ _ _ K K1 K2 (Real.exp K) hK hK1 hK2 (Real.exp_pos K).le
    hVal.1 hDer.1 hDer.2 hVal.2.1

end Papers.GeneralFunctional.RevisedEqd.EqdExponentialComponents

end

section
-- Source: EqdSmoothDirectionComponents.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd.EqdSmoothDirectionComponents

open Papers.GeneralFunctional.EqdSmoothDirectionComponents

lemma anchor_cutoff_moments_regular {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r CD Ce : ℝ, ∃ χ : ℝ → ℝ,
      0 < r ∧ r ≤ 1/16 ∧ 0 ≤ CD ∧ 0 ≤ Ce ∧ ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ Set.Icc (2*r) (1-2*r), χ y = 1) ∧ tsupport χ ⊆ Set.Ioo (r/2) (1-r/2) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∀ x,
        let e := fun z : ℝ × ℝ => χ z.2*(Definitions.AlphaInvariantDelta
          (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (eqdQuantileRaw pa q (x,z.1))).2 z.2
        let dLeft := fun t => (Definitions.AlphaInvariantDelta
          (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 (2*r)
        let A := fun t => dLeft t-∫ y in (0 : ℝ)..2*r, e (t,y)
        let B := fun t => -(∫ y in (0 : ℝ)..1, e (t,y))-A t
        (∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (fun y => e (t,y))) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous
          (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ Ce) ∧
        ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD) ∧
        ContDiffOn ℝ 1 A (Set.Icc (0 : ℝ) 1) ∧ ContDiffOn ℝ 1 B (Set.Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin A (Set.Icc 0 1) t| ≤ CD+Ce ∧
          |derivWithin B (Set.Icc 0 1) t| ≤ Ce+(CD+Ce)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,CD,Ce,hr,hsmall,hCD,hCe,hBand,hReg⟩ := EqdExponentialComponents.anchor_exp_treatment_regular
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨χ,hχ,hχcomp,hχrange,hχone,hχsupp⟩ := EqdInvariantExtensionComponents.fixed_cutoff r hr hsmall
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  refine ⟨r,CD,Ce,χ,hr,hsmall,hCD,hCe,hχ,hχcomp,hχrange,hχone,hχsupp,hBand,?_⟩
  intro x
  let γ := fun t => eqdQuantileRaw pa q (x,t)
  let d := fun z : ℝ × ℝ => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (γ z.1)).2 z.2
  let e := fun z : ℝ × ℝ => χ z.2*d z
  let dLeft := fun t => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (γ t)).1 (2*r)
  let a := r/2
  let b := 1-r/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hab : a < b := by dsimp only [a,b]; linarith
  have hΓ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  have hΓ01 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ha.trans (hΓ t ht).1,(hΓ t ht).2.trans hb1⟩
  have hdT (y : ℝ) (hy : y ∈ Set.Icc a b) : ContDiffOn ℝ 1 (fun t => d (t,y)) (Set.Icc (0 : ℝ) 1) :=
    (hReg x y hy).2.1
  have heT : ∀ y, ContDiffOn ℝ 1 (fun t => e (t,y)) (Set.Icc (0 : ℝ) 1) :=
    cutoff_treatment_C1 χ d a b hχsupp hdT
  have hdC2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffOn ℝ 2 (fun y => d (t,y)) (Set.Icc a b) := by
    let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hL : ContDiffOn ℝ 2 (Definitions.AlphaInvariantLambda f (γ t)) (Set.Icc a b) :=
      UnivariateAverageComponents.removable_ratio_C2 f (γ t) a b (l/u) hN.2.1
        (div_pos hb.1 hb.2.1) hN.2.2 ha (hΓ t ht).1 (hΓ t ht).2 hb1
    exact (EqdInvariantExtensionComponents.exp_primitive_C2 _ (γ t) a b hab
      (Set.Ioo_subset_Icc_self (hΓ t ht)) hL).2
  have heC2 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ 2 (fun y => e (t,y)) :=
    EqdInvariantExtensionComponents.cutoff_C2 χ _ a b hχ (hdC2 t ht) hχsupp
  have hmPos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := by
    have hm := EqdInvariantBoundsComponents.section_marginal_bounds _ l u
      ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
    exact hb.1.trans_le hm.1
  let F := fun z : ℝ × ℝ => Definitions.AlphaInvariantLambda (fun v => pa ((x,z.1),v)) (γ z.1) z.2
  let Ft := fun z : ℝ × ℝ => derivWithin (fun v => F (v,z.2)) (Set.Icc 0 1) z.1
  have hγC := EqdTreatmentComponents.anchor_quantile_C1 μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed x
  have hJoint := EqdExponentialComponents.mixed_lambda_joint_regular pa hmpa x γ hγC hΓ01 a b l ha hb1 hb.1
    (fun t ht y hy => (hB x t y ht hy).1)
  have hD (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc a b) :
      HasDerivWithinAt (fun t => F (t,y)) (Ft (t,y)) (Set.Icc 0 1) t :=
    ((EqdTreatmentComponents.mixed_lambda_treatment_C1 pa hmpa x γ hγC hΓ01 y l
      ⟨ha.trans_le hy.1,hy.2.trans_lt hb1⟩ hb.1 (fun t ht v hv => (hB x t v ht hv).1)).differentiableOn
      (by norm_num) t ht).hasDerivWithinAt
  have hExp := EqdExponentialComponents.exponential_joint_regular F Ft a b hab hJoint.1 hJoint.2 hD γ hγC hΓ
  have hdtY (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn
      (fun y => derivWithin (fun v => d (v,y)) (Set.Icc 0 1) t) (Set.Icc a b) := by
    have hRaw := hExp.2.2.2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    apply hRaw.congr
    intro y _hy
    have hEq (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : d (v,y) =
        F (v,y)*Real.exp (∫ u in γ v..y, F (v,u)) := by
      dsimp only [d]
      rw [EqdLambdaBoundsComponents.delta_div_const _ _ _ (hmPos v hv).ne']
      rfl
    exact derivWithin_congr hEq (hEq t ht)
  have heYT (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Continuous (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) := by
    have hEq : (fun y => derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t) =
        (fun y => χ y*derivWithin (fun v => d (v,y)) (Set.Icc 0 1) t) := by
      funext y
      exact cutoff_treatment_derivative χ d a b hχsupp hdT t y ht
    rw [hEq]
    exact cutoff_continuous χ _ a b hχ.continuous (hdtY t ht) hχsupp
  have heTB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
      |derivWithin (fun v => e (v,y)) (Set.Icc 0 1) t| ≤ Ce := by
    rw [cutoff_treatment_derivative χ d a b hχsupp hdT t y ht]
    exact cutoff_product_bound_on χ _ a b Ce hCe hχrange hχsupp
      (fun y hy => ((hReg x y hy).2.2 t ht).2) y
  have h2r : 2*r ∈ Set.Icc a b := by dsimp only [a,b]; constructor <;> linarith
  have hDl : ContDiffOn ℝ 1 dLeft (Set.Icc (0 : ℝ) 1) := (hReg x (2*r) h2r).1
  have hDlB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |derivWithin dLeft (Set.Icc 0 1) t| ≤ CD :=
    ((hReg x (2*r) h2r).2.2 t ht).1
  have hCoef := moment_coefficients_regular e dLeft (2*r) Ce CD (by constructor <;> linarith) hCe hCD
    heT (fun t ht => (heC2 t ht).continuous) heYT heTB hDl hDlB
  exact ⟨heT,heC2,heYT,heTB,hDl,hDlB,hCoef⟩

lemma anchor_cutoff_outcome_bounds {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (r : ℝ) (hr : 0 < r) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hχcomp : HasCompactSupport χ)
    (hχsupp : tsupport χ ⊆ Set.Ioo (r/2) (1-r/2))
    (hBand : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
      eqdQuantileRaw (eqdAnchorDensity μX P l u CX CY₁ CY₂) q (x,t) ∈ Set.Icc (4*r) (1-4*r)) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ E0 E1 E2 : ℝ, 0 ≤ E0 ∧ 0 ≤ E1 ∧ 0 ≤ E2 ∧
      ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
        let e := fun v => χ v*(Definitions.AlphaInvariantDelta
          (fun w => pa ((x,t),w)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).2 v
        |e y| ≤ E0 ∧ |deriv e y| ≤ E1 ∧ |deriv (deriv e) y| ≤ E2 := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨C0,C1,C2,hC0,hC1,hC2,hχB⟩ := compact_C2_jet_bounds χ hχ hχcomp
  obtain ⟨M1,M2,hM1,hM2,hY⟩ := EqdExponentialComponents.anchor_delta_outcome_uniform_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  let K := (CY₁/l)/(l/u)
  let M0 := K*Real.exp K
  have hK : 0 ≤ K := hZero.1
  have hM0 : 0 ≤ M0 := mul_nonneg hK (Real.exp_pos K).le
  refine ⟨C0*M0,C1*M0+C0*M1,C2*M0+2*C1*M1+C0*M2,by positivity,by positivity,by positivity,?_⟩
  intro x t ht y
  let f := fun v => pa ((x,t),v)/eqdMarginal pa (x,t)
  let center := eqdQuantileRaw pa q (x,t)
  let d := (Definitions.AlphaInvariantDelta f center).2
  let a := r/2
  let b := 1-r/2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hΓ : center ∈ Set.Ioo a b := by
    have hh := hBand x t ht
    dsimp only [a,b]
    constructor <;> linarith [hh.1,hh.2]
  have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
    μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
  have hdC2 : ContDiffOn ℝ 2 d (Set.Icc a b) := delta_C2_on f center a b (l/u) hN.2.1
    (div_pos hb.1 hb.2.1) hN.2.2 ha hΓ.1 hΓ.2 hb1
  have hdB (v : ℝ) (hv : v ∈ Set.Icc a b) : |d v| ≤ M0 ∧ |deriv d v| ≤ M1 ∧ |deriv (deriv d) v| ≤ M2 := by
    have hv01 : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha.trans_le hv.1,hv.2.trans_lt hb1⟩
    have hval := (hZero.2 x t ht v (Set.Ioo_subset_Icc_self hv01)).2.2
    exact ⟨hval,hY x t ht v hv01⟩
  exact cutoff_outcome_jet_bounds χ d a b C0 C1 C2 M0 M1 M2 hχ hdC2 hχsupp
    ⟨hC0,hC1,hC2⟩ ⟨hM0,hM1,hM2⟩ hχB hdB y

set_option maxHeartbeats 1000000 in
lemma anchor_bounded_regular_extension {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧
      0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ bar : (X × ℝ) × ℝ → ℝ, Measurable bar ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => bar ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => bar ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |bar ((x,t),y)| ≤ C0 ∧
          |derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => bar ((x,t),v)) y| ≤ CY ∧
          |deriv (deriv (fun v => bar ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => bar ((x,t),y)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r) ∧
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), bar ((x,t),y)) = 1) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,CD,Ce,χ,hr,hsmall,hCD,hCe,hχ,hχcomp,hχrange,hχone,hχsupp,hBand,hReg⟩ :=
    anchor_cutoff_moments_regular μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨ηL,ηR,hL,hR,hLcomp,hRcomp,_hsL,_hsR,hL1,hR1,hLl,hRl,hzero⟩ :=
    EqdInvariantExtensionComponents.fixed_bumps r hr hsmall
  obtain ⟨L0,L1,L2,hL0,hL1n,hL2,hLB⟩ := compact_C2_jet_bounds ηL hL hLcomp
  obtain ⟨R0,R1,R2,hR0,hR1n,hR2,hRB⟩ := compact_C2_jet_bounds ηR hR hRcomp
  obtain ⟨E0,E1,E2,hE0,hE1,hE2,heB⟩ := anchor_cutoff_outcome_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed r hr χ hχ hχcomp hχsupp hBand
  let K := (CY₁/l)/(l/u)
  let A0 := Real.exp K+E0
  let B0 := E0+A0
  have hA0 : 0 ≤ A0 := add_nonneg (Real.exp_pos K).le hE0
  have hB0 : 0 ≤ B0 := add_nonneg hE0 hA0
  let C0 := E0+A0*L0+B0*R0
  let CT := Ce+(CD+Ce)*L0+(Ce+(CD+Ce))*R0
  let CY := E1+A0*L1+B0*R1
  let CYY := E2+A0*L2+B0*R2
  let e := fun (x : X) (z : ℝ × ℝ) => χ z.2*(Definitions.AlphaInvariantDelta
    (fun v => pa ((x,z.1),v)/eqdMarginal pa (x,z.1)) (eqdQuantileRaw pa q (x,z.1))).2 z.2
  let dl := fun (x : X) t => (Definitions.AlphaInvariantDelta
    (fun v => pa ((x,t),v)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t))).1 (2*r)
  let raw := fun (x : X) t y => EqdInvariantExtensionComponents.momentCorrection
    (fun v => e x (t,v)) (dl x t) (2*r) ηL ηR y
  have hRawT (x : X) (y : ℝ) : ContDiffOn ℝ 1 (fun t => raw x t y) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => raw x v y) (Set.Icc 0 1) t| ≤ CT := by
    rcases hReg x with ⟨heT,heC2,heYT,heTB,hdlT,hdlB,_hA,_hB,_hAB⟩
    exact momentCorrection_treatment_regular (e x) (dl x) ηL ηR (2*r) Ce CD L0 R0
      (by constructor <;> linarith) hCe hCD heT (fun t ht => (heC2 t ht).continuous) heYT heTB hdlT hdlB
      (fun y => (hLB y).1) (fun y => (hRB y).1) y
  have hZero := EqdInvariantBoundsComponents.normalized_anchor_formula_bounds
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have hCoeff (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 ∧
      |-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))| ≤ B0 := by
    have hI2 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 (2*r) E0
      (by norm_num) (by constructor <;> linarith) hE0 (fun y _hy => (heB x t ht y).1)
    have hI1 := EqdInvariantBoundsComponents.signed_integral_abs_bound (fun y => e x (t,y)) 0 1 E0
      (by norm_num) (by norm_num) hE0 (fun y _hy => (heB x t ht y).1)
    have hDl : |dl x t| ≤ Real.exp K := (hZero.2 x t ht (2*r) (by constructor <;> linarith)).2.1
    have hA : |dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y)| ≤ A0 :=
      (abs_sub _ _).trans (add_le_add hDl hI2)
    exact ⟨hA,(abs_sub _ _).trans (add_le_add (by simpa only [abs_neg] using hI1) hA)⟩
  have hRawY (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ 2 (raw x t) ∧ ∀ y, |raw x t y| ≤ C0 ∧ |deriv (raw x t) y| ≤ CY ∧
        |deriv (deriv (raw x t)) y| ≤ CYY := by
    have heC2 := (hReg x).2.1 t ht
    exact linear_C2_jet_bounds (fun y => e x (t,y)) ηL ηR
      (dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))
      (-(∫ y in (0 : ℝ)..1, e x (t,y))-(dl x t-∫ y in (0 : ℝ)..2*r, e x (t,y))) A0 B0 E0 E1 E2 L0 L1 L2 R0 R1 R2
      heC2 hL hR (hCoeff x t ht) (heB x t ht) hLB hRB
  let eF : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z => e z.1.1 (z.1.2,z.2)
  let dlF : X × Set.Icc (0 : ℝ) 1 → ℝ := fun z => dl z.1 z.2
  have hMeas := EqdInvariantMeasurableComponents.measurable_anchor_exp_delta
    μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  have heMeas : Measurable eF := (hχ.continuous.measurable.comp measurable_snd).mul hMeas.2
  have hEval : Measurable (fun z : X × Set.Icc (0 : ℝ) 1 => (z,(2*r : ℝ))) := measurable_id.prodMk measurable_const
  have hdlMeas := hMeas.1.comp hEval
  change Measurable dlF at hdlMeas
  let frame : (X × Set.Icc (0 : ℝ) 1) × ℝ → ℝ := fun z =>
    EqdInvariantExtensionComponents.momentCorrection (fun v => eF (z.1,v)) (dlF z.1) (2*r) ηL ηR z.2
  have hFrame : Measurable frame := EqdInvariantExtensionComponents.measurable_momentCorrection eF heMeas dlF hdlMeas
    (2*r) ηL ηR hL.continuous.measurable hR.continuous.measurable
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × Set.Icc (0 : ℝ) 1 := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk (hClamp.comp measurable_snd)
  let bar : (X × ℝ) × ℝ → ℝ := fun z => frame (cmap z.1,z.2)
  have hBar : Measurable bar := hFrame.comp ((hCmap.comp measurable_fst).prodMk measurable_snd)
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (fun y => bar ((x,t),y)) = raw x t := by
    funext y
    simp only [bar,frame,eF,dlF,cmap,clamp,Set.projIcc_of_mem _ ht]
    rfl
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : bar ((x,t),y) = raw x t y := congrFun (hOn x t ht) y
  refine ⟨r,C0,CT,CY,CYY,hr,hsmall,by dsimp only [C0]; positivity,
    by dsimp only [CT]; positivity,by dsimp only [CY]; positivity,by dsimp only [CYY]; positivity,hBand,bar,hBar,?_,?_,?_,?_⟩
  · intro x y
    exact (hRawT x y).1.congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact (hRawY x t ht).1
  · intro x t ht y
    have hY := (hRawY x t ht).2 y
    have hT := (hRawT x y).2 t ht
    change |bar ((x,t),y)| ≤ C0 ∧ _
    rw [hAt x y t ht]
    have hTVal := derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht)
    rw [hTVal,hOn x t ht]
    exact ⟨hY.1,hT,hY.2⟩
  · intro x t ht
    rw [hOn x t ht]
    let f := fun y => pa ((x,t),y)/eqdMarginal pa (x,t)
    let γ := eqdQuantileRaw pa q (x,t)
    have hΓ : 2*r < γ ∧ γ < 1-2*r := by
      have hh := hBand x t ht
      constructor <;> linarith [hh.1,hh.2]
    have heC2 := (hReg x).2.1 t ht
    have hmom := EqdInvariantExtensionComponents.momentCorrection_moments (fun y => e x (t,y)) ηL ηR
      (dl x t) (2*r) (by constructor <;> linarith) heC2.continuous.continuousOn.integrableOn_Icc
      hL.continuous.continuousOn.integrableOn_Icc hR.continuous.continuousOn.integrableOn_Icc hL1 hR1 hLl hRl
    have hmatch (y : ℝ) (hy : y ∈ Set.Icc (2*r) (1-2*r)) :
        raw x t y = (Definitions.AlphaInvariantDelta f γ).2 y := by
      change EqdInvariantExtensionComponents.momentCorrection _ _ _ _ _ y = _
      rw [EqdInvariantExtensionComponents.momentCorrection_matches _ ηL ηR _ _ _ hzero y hy]
      change χ y*(Definitions.AlphaInvariantDelta f γ).2 y = _
      rw [hχone y hy,one_mul]
    have hExt : Assumptions.AlphaInvariantExtension f (raw x t) γ (2*r) (1-2*r) :=
      ⟨(hRawY x t ht).1.contDiffOn,hmatch,hmom⟩
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hLam := UnivariateAverageComponents.removable_ratio_C2 f γ (2*r) (1-2*r) (l/u) hN.2.1
      (div_pos hb.1 hb.2.1) hN.2.2 (by positivity) hΓ.1 hΓ.2 (by linarith)
    have hDer := UnivariateInvariantComponents.exp_primitive_within (Definitions.AlphaInvariantLambda f γ)
      γ (2*r) (1-2*r) (hΓ.1.trans hΓ.2) ⟨hΓ.1.le,hΓ.2.le⟩ hLam.continuousOn
    have hpref := UnivariateInvariantComponents.matching_extension_integral
      (Definitions.AlphaInvariantDelta f γ).1 (Definitions.AlphaInvariantDelta f γ).2 (raw x t)
      (2*r) (1-2*r) (by positivity) (by linarith) (hΓ.1.trans hΓ.2) hDer
      (hRawY x t ht).1.continuous.continuousOn hmatch hmom.1 γ ⟨hΓ.1.le,hΓ.2.le⟩
    exact ⟨hExt,hpref.trans (by simp [Definitions.AlphaInvariantDelta])⟩

set_option maxHeartbeats 1000000 in
lemma anchor_smooth_direction {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
    let ν := (μX.prod intervalReference).prod intervalReference
    ∃ r C0 CT CY CYY : ℝ, 0 < r ∧ r ≤ 1/16 ∧ 0 ≤ C0 ∧ 0 ≤ CT ∧ 0 ≤ CY ∧ 0 ≤ CYY ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → eqdQuantileRaw pa q (x,t) ∈ Set.Icc (4*r) (1-4*r)) ∧
      ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
        Measurable h ∧ Integrable h ν ∧ ν.withDensityᵥ h = H ∧ eLpNorm h ⊤ ν < ⊤ ∧
        (∀ x y, ContDiffOn ℝ 1 (fun t => h ((x,t),y)) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ContDiff ℝ 2 (fun y => h ((x,t),y))) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ y,
          |h ((x,t),y)| ≤ C0 ∧ |derivWithin (fun v => h ((x,v),y)) (Set.Icc 0 1) t| ≤ CT ∧
          |deriv (fun v => h ((x,t),v)) y| ≤ CY ∧ |deriv (deriv (fun v => h ((x,t),v))) y| ≤ CYY) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          Assumptions.AlphaInvariantExtension (fun y => pa ((x,t),y)/eqdMarginal pa (x,t))
            (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) (eqdQuantileRaw pa q (x,t)) (2*r) (1-2*r)) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x,t),y)) = 0) ∧
        (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), h ((x,t),y)) = eqdMarginal pa (x,t) ∧
          0 < eqdMarginal pa (x,t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  let ν := (μX.prod intervalReference).prod intervalReference
  let : IsFiniteMeasure intervalReference := by dsimp only [intervalReference]; infer_instance
  obtain ⟨r,B0,BT,BY,BYY,hr,hsmall,hB0,hBT,hBY,hBYY,hBand,bar,hBar,hBarT,hBarY,hBarB,hExt⟩ :=
    anchor_bounded_regular_extension μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hs,_hcpa,hmpa,hB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpa := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hmMeas : Measurable (eqdMarginal pa) := WeakIntervalComponents.measurable_interval_integral pa hpa.1
    (fun _ => 0) (fun _ => 1) measurable_const measurable_const (fun _ => by norm_num)
  have hmB (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : l ≤ eqdMarginal pa (x,t) ∧ eqdMarginal pa (x,t) ≤ u :=
    EqdInvariantBoundsComponents.section_marginal_bounds _ l u ((hs x).2.1 t ht).continuousOn (hB x t · ht ·)
  have hmPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < eqdMarginal pa (x,t) := hb.1.trans_le (hmB x t ht).1
  have hmReg (x : X) : ContDiffOn ℝ 1 (fun t => eqdMarginal pa (x,t)) (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t| ≤ CX := by
    have hCont := EqdAnchorComponents.mixed_basic_continuity pa hmpa x
    have hPX (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn
        (fun y => derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t) (Set.Icc (0 : ℝ) 1) :=
      hCont.2.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨ht,hy⟩)
    have hXB (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        |derivWithin (fun v => pa ((x,v),y)) (Set.Icc 0 1) t| ≤ CX := by
      have hh := ((hs x).2.2 t ht y hy).2.2.1
      simpa only [show 2*(CX/2)=CX by ring] using hh
    have hP := prefix_treatment_regular (fun z => pa ((x,z.1),z.2)) 1 CX (by norm_num) hd.1.le
      (fun y hy => (hs x).1 y hy) (fun t ht => ((hs x).2.1 t ht).continuousOn) hPX hXB
    exact ⟨hP.1,fun t ht => (hP.2 t ht).2⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 (by norm_num)
  have hClamp : Measurable clamp := continuous_projIcc.measurable
  let cmap : X × ℝ → X × ℝ := fun z => (z.1,clamp z.2)
  have hCmap : Measurable cmap := measurable_fst.prodMk ((measurable_subtype_coe.comp hClamp).comp measurable_snd)
  let h : (X × ℝ) × ℝ → ℝ := fun z => eqdMarginal pa (cmap z.1)*bar (cmap z.1,z.2)
  have hMeas : Measurable h := ((hmMeas.comp hCmap).comp measurable_fst).mul
    (hBar.comp ((hCmap.comp measurable_fst).prodMk measurable_snd))
  have hBound (z : (X × ℝ) × ℝ) : |h z| ≤ u*B0 := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (hmPos z.1.1 (clamp z.1.2) (clamp z.1.2).property)]
    exact mul_le_mul (hmB z.1.1 (clamp z.1.2) (clamp z.1.2).property).2
      (hBarB z.1.1 (clamp z.1.2) (clamp z.1.2).property z.2).1 (abs_nonneg _) hb.2.1.le
  have hInt : Integrable h ν := (integrable_const (u*B0)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hNorm : eLpNorm h ⊤ ν ≤ ENNReal.ofReal (u*B0) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun z => by simpa only [Real.norm_eq_abs] using hBound z))
  have hOn (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (fun y => h ((x,t),y)) = (fun y => eqdMarginal pa (x,t)*bar ((x,t),y)) := by
    funext y
    simp only [h,cmap,clamp,Set.projIcc_of_mem _ ht]
  have hAt (x : X) (y t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      h ((x,t),y) = eqdMarginal pa (x,t)*bar ((x,t),y) := congrFun (hOn x t ht) y
  have hu0 : 0 ≤ u := hb.2.1.le
  have hCX0 : 0 ≤ CX := hd.1.le
  refine ⟨r,u*B0,CX*B0+u*BT,u*BY,u*BYY,hr,hsmall,by positivity,by positivity,by positivity,by positivity,
    hBand,ν.withDensityᵥ h,h,hMeas,hInt,rfl,hNorm.trans_lt ENNReal.ofReal_lt_top,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    exact ((hmReg x).1.mul (hBarT x y)).congr (fun t ht => hAt x y t ht)
  · intro x t ht
    rw [hOn x t ht]
    exact contDiff_const.mul (hBarY x t ht)
  · intro x t ht y
    have hBase := hBarB x t ht y
    have hT := ((((hmReg x).1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt).mul
      (((hBarT x y).differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have hTv : derivWithin (fun v => eqdMarginal pa (x,v)*bar ((x,v),y)) (Set.Icc 0 1) t =
        derivWithin (fun v => eqdMarginal pa (x,v)) (Set.Icc 0 1) t*bar ((x,t),y) +
        eqdMarginal pa (x,t)*derivWithin (fun v => bar ((x,v),y)) (Set.Icc 0 1) t :=
      hT.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
    refine ⟨hBound ((x,t),y),?_,?_,?_⟩
    · rw [derivWithin_congr (fun v hv => hAt x y v hv) (hAt x y t ht),hTv]
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul ((hmReg x).2 t ht) hBase.1 (abs_nonneg _) hd.1.le)
        (by rw [abs_mul,abs_of_pos (hmPos x t ht)]; exact mul_le_mul (hmB x t ht).2 hBase.2.1 (abs_nonneg _) hb.2.1.le))
    · rw [hOn x t ht,deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.1 (abs_nonneg _) hb.2.1.le
    · rw [hOn x t ht,deriv_const_mul_field',deriv_const_mul_field,abs_mul,abs_of_pos (hmPos x t ht)]
      exact mul_le_mul (hmB x t ht).2 hBase.2.2.2 (abs_nonneg _) hb.2.1.le
  · intro x t ht
    have hDiv : (fun y => h ((x,t),y)/eqdMarginal pa (x,t)) = (fun y => bar ((x,t),y)) := by
      funext y
      rw [hAt x y t ht]
      field_simp [(hmPos x t ht).ne']
    rw [hDiv]
    exact (hExt x t ht).1
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).1.2.2.2,mul_zero]
  · intro x t ht
    rw [hOn x t ht,intervalIntegral.integral_const_mul,(hExt x t ht).2,mul_one]
    exact ⟨rfl,hmPos x t ht⟩

end Papers.GeneralFunctional.RevisedEqd.EqdSmoothDirectionComponents

end

section
-- Source: T24.lean
open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.RevisedEqd

open Papers.GeneralFunctional

set_option maxHeartbeats 1000000 in
theorem CorEqdAlphaInvariantPerturbation {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY₁ CY₂ q : ℝ) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p)
    (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p) :
    let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
                                                                       
                                                                                           
    ∃ H : SignedMeasure ((X × ℝ) × ℝ), ∃ h : (X × ℝ) × ℝ → ℝ,
      Measurable h ∧ Integrable h ((μX.prod intervalReference).prod intervalReference) ∧
      ((μX.prod intervalReference).prod intervalReference).withDensityᵥ h = H ∧
      eLpNorm h ⊤ ((μX.prod intervalReference).prod intervalReference) < ⊤ ∧
      ∃ ct : ℝ, 0 < ct ∧
      ∃ rawPath : ℝ → (X × ℝ) × ℝ → ℝ,
      Assumptions.NewPin63 pa h ct rawPath ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 → (∫ y in (0 : ℝ)..1, h ((x, t), y)) = 0) ∧
      (∀ s : ℝ, |s| ≤ ct →
        RepresentsDensity ((μX.prod intervalReference).prod intervalReference)
          (signedPathLaw P H s) (rawPath s) ∧
        EqdWeakDomain μX l u CX CY₁ CY₂ (rawPath s) ∧
        EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) ∧
        ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
          let γs := eqdQuantileRaw (rawPath s) q (x, t)
          rawPath s ((x, t), γs) = pa ((x, t), eqdQuantileRaw pa q (x, t))) ∧
      (∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
        (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x, t), h ((x, t), y)) =
          eqdMarginal pa (x, t) ∧ 0 < eqdMarginal pa (x, t)) := by
  let pa := eqdAnchorDensity μX P l u CX CY₁ CY₂
  obtain ⟨r,C0,CT,CY,CYY,hr,hsmall,hC0,hCT,hCY,hCYY,hBand,H,h,hm,hi,hH,hnorm,hT,hY,hB,hExt,h0,hPref⟩ :=
    EqdSmoothDirectionComponents.anchor_smooth_direction μX P p l u CX CY₁ CY₂ q hq hp hc hb hd hmixed
  obtain ⟨hpa,_hcpa,_hmpa,hpaB⟩ := eqdAnchorDensity_regular μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  have hpaRep := eqdAnchorDensity_represents μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed
  obtain ⟨ct,hct,hStep⟩ := EqdInvariantPathComponents.common_step l u CX CY₁ CY₂ r C0 CT CY CYY
    hb.1 hb.2.1 hd.1 hd.2.1 hd.2.2.1 hr hC0 hCT hCY hCYY
  let rawPath := fun (s : ℝ) (o : (X × ℝ) × ℝ) => pa o+s*h o
  refine ⟨H,h,hm,hi,hH,hnorm,ct,hct,rawPath,?_,h0,?_,hPref⟩
  · intro s _hs
    rfl
  · intro s hs
    have hstep := hStep s hs
    have hSmooth : EqdSmoothDomain l u CX CY₁ CY₂ (rawPath s) :=
      EqdInvariantPathComponents.affine_smooth_domain pa h l u CX CY₁ CY₂ C0 CT CY CYY s hpa (fun x t ht y hy => hpaB x t y ht hy) hT hY hB
        ⟨hstep.1,hstep.2.1,hstep.2.2.1,hstep.2.2.2.1,hstep.2.2.2.2.1⟩
    have hPos (x : X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        0 < rawPath s ((x,t),y) := by
      have hh := ((hSmooth x).2.2 t ht y hy).1
      linarith [hb.1]
    have hMeas : Measurable (rawPath s) := hpaRep.1.add (measurable_const.mul hm)
    have hLaw := EqdInvariantPathComponents.affine_actual_pathlaw μX P pa h H hpaRep hm hi hH h0 s (fun x t ht y hy => (hPos x t ht y hy).le)
    have hWeak := eqd_smooth_domain_subset_weak μX l u CX CY₁ CY₂ (rawPath s) hMeas hSmooth
    refine ⟨hLaw,hWeak,hSmooth,?_⟩
    intro x t ht
    let m := eqdMarginal pa (x,t)
    let f := fun y => pa ((x,t),y)/m
    let bar := fun y => h ((x,t),y)/m
    have hmPos : 0 < m := (hPref x t ht).2
    have hN := EqdInvariantMeasurableComponents.normalized_anchor_sections
      μX P p l u CX CY₁ CY₂ hp hc hb hd hmixed x t ht
    have hBase : Assumptions.AlphaInvariantDensity f (l/u) :=
      ⟨hN.1,hN.2.1,div_pos hb.1 hb.2.1,hN.2.2⟩
    have hQ0 := EqdInvariantMeasurableComponents.normalized_quantile_eq pa (x,t) q hN.1 hq
    have hInterval : Assumptions.AlphaInvariantInterval (2*r)
        (Definitions.UnivariateQuantile f q hBase.1 hq) (1-2*r) := by
      rw [hQ0]
      have hh := hBand x t ht
      exact ⟨by positivity,by linarith [hh.1],by linarith [hh.2],by linarith⟩
    have hExtension : Assumptions.AlphaInvariantExtension f bar
        (Definitions.UnivariateQuantile f q hBase.1 hq) (2*r) (1-2*r) := by
      rw [hQ0]
      exact hExt x t ht
    have hBar0 : (∫ y in (0 : ℝ)..1, bar y) = 0 := by
      rw [intervalIntegral.integral_div,h0 x t ht,zero_div]
    have hAlg (y : ℝ) : f y+s*bar y = rawPath s ((x,t),y)/m := by
      dsimp only [f,bar,rawPath]
      rw [add_div,mul_div_assoc]
    have hPertC : ContinuousOn (fun y => f y+s*bar y) (Set.Icc (0 : ℝ) 1) :=
      hBase.2.1.continuousOn.add (continuousOn_const.mul hExtension.1.continuousOn)
    have hFi : IntervalIntegrable f volume 0 1 := hBase.2.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hBi : IntervalIntegrable bar volume 0 1 := hExtension.1.continuousOn.intervalIntegrable_of_Icc (by norm_num)
    have hPert : unitIntervalDensity (fun y => f y+s*bar y) := by
      refine ⟨hPertC.integrableOn_Icc,?_,?_⟩
      · intro y hy
        change 0 ≤ f y+s*bar y
        rw [hAlg y]
        exact div_nonneg (hPos x t ht y hy).le hmPos.le
      · rw [intervalIntegral.integral_add hFi (hBi.const_mul s),intervalIntegral.integral_const_mul,
          hBase.1.2.2,hBar0,mul_zero,add_zero]
    have hMass : eqdMarginal (rawPath s) (x,t) = m := by
      change (∫ y in (0 : ℝ)..1, pa ((x,t),y)+s*h ((x,t),y)) = m
      rw [intervalIntegral.integral_add (((hpa x).2.1 t ht).continuousOn.intervalIntegrable_of_Icc (by norm_num))
        (((hY x t ht).continuous.continuousOn.intervalIntegrable_of_Icc (by norm_num)).const_mul s),
        intervalIntegral.integral_const_mul,h0 x t ht,mul_zero,add_zero]
      rfl
    have hNormFn : (fun y => f y+s*bar y) = (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      funext y
      rw [hMass]
      exact hAlg y
    have hUnit : unitIntervalDensity (fun y => rawPath s ((x,t),y)/eqdMarginal (rawPath s) (x,t)) := by
      rw [← hNormFn]
      exact hPert
    have hQpert : Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq = eqdQuantileRaw (rawPath s) q (x,t) := by
      have hh := EqdInvariantMeasurableComponents.normalized_quantile_eq (rawPath s) (x,t) q hUnit hq
      unfold Definitions.UnivariateQuantile at hh
      rw [← hNormFn] at hh
      exact hh
    have hRootData := EqdAnchorComponents.positive_density_quantile_root ((hpa x).2.1 t ht).continuousOn
      (fun y hy => hb.1.trans_le (hpaB x t y ht hy).1) q hq
    have hRoot : (∫ y in (0 : ℝ)..eqdQuantileRaw pa q (x,t), pa ((x,t),y)) = q*m := hRootData.2.1
    have hLoc : eqdQuantileRaw (rawPath s) q (x,t) ∈ Set.Icc (2*r) (1-2*r) :=
      EqdInvariantPathComponents.affine_quantile_location (fun y => pa ((x,t),y)) (fun y => h ((x,t),y)) q l r C0 s
        (eqdQuantileRaw pa q (x,t)) ((hpa x).2.1 t ht).continuousOn (hY x t ht).continuous.continuousOn
        hq hb.1 hr hsmall hC0 (fun y hy => (hpaB x t y ht hy).1) (fun y _hy => (hB x t ht y).1)
        (h0 x t ht) (hBand x t ht) hRoot hstep.2.2.2.2.2 (hPos x t ht)
    have hAlphaLoc : Assumptions.AlphaInvariantQuantileLocation
        (Definitions.AlphaInvariantPerturbedQuantile f bar s q hPert hq) (2*r) (1-2*r) := by
      rw [hQpert]
      exact hLoc
    have hInv := AlphaInvariantPerturbation f bar q (l/u) s (2*r) (1-2*r)
      hBase hq hInterval hExtension hPert hAlphaLoc
    rw [hQpert,hQ0] at hInv
    have hScaled := congrArg (fun v : ℝ => v*m) hInv
    dsimp only [f,bar] at hScaled
    field_simp [hmPos.ne'] at hScaled
    exact hScaled

end Papers.GeneralFunctional.RevisedEqd

end
