module

public import Papers.GeneralFunctional.EqdVerificationComponents
public import Papers.GeneralFunctional.AteRawDirectionComponents

/-!
# Quantile-derivative example: reweighting in the control covariates stays in the model

Multiplying the regular anchor density by a function of the control covariates with values
between one half and two keeps it in the smooth density domain, and the direction that reweights
the anchor law by a bounded centred function of the control covariates is a joint perturbation of
the model, with the covariate-treatment marginal moving along.
Source: `sections/main/examples.tex`, Theorem `thm:eqd`, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdFloorFree
open AEGeneration

variable {X : Type*} [MeasurableSpace X]

/-- [A density in the smooth domain with half budgets and values between the two
bounds](hyp:hp,hpB,hl), multiplied by [a function of the control covariates with values between
one half and two](hyp:hs), [is in the smooth domain with the full budgets](goal). -/
lemma scaled_smooth_domain (p : (X × ℝ) × ℝ → ℝ) (s : X → ℝ) (l u CX CY CYY : ℝ)
    (hp : EqdSmoothDomain l u (CX/2) (CY/2) (CYY/2) p)
    (hpB : ∀ x t y, t ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      l ≤ p ((x,t),y) ∧ p ((x,t),y) ≤ u)
    (hl : 0 ≤ l) (hs : ∀ x, 1/2 ≤ s x ∧ s x ≤ 2) :
    EqdSmoothDomain l u CX CY CYY (fun o => s o.1.1 * p o) := by
  intro x
  obtain ⟨hT,hY,hB⟩ := hp x
  refine ⟨fun y hy => (contDiffOn_const (c := s x)).mul (hT y hy),
    fun t ht => (contDiffOn_const (c := s x)).mul (hY t ht),
    fun t ht y hy => ?_⟩
  obtain ⟨-,-,h3,h4,h5⟩ := hB t ht y hy
  have hpb := hpB x t y ht hy
  have hs0 : 0 ≤ s x := by linarith [(hs x).1]
  have hinner : (fun v => derivWithin (fun w => s x * p ((x,t),w)) (Icc (0 : ℝ) 1) v) =
      fun v => s x * derivWithin (fun w => p ((x,t),w)) (Icc (0 : ℝ) 1) v := by
    funext v
    exact derivWithin_const_mul_field (s x)
  have hmul : ∀ D C : ℝ, |D| ≤ 2 * (C/2) → |s x * D| ≤ 2 * C := by
    intro D C hD
    rw [abs_mul,abs_of_nonneg hs0]
    linarith [mul_le_mul_of_nonneg_right (hs x).2 (abs_nonneg D)]
  change l/2 ≤ s x * p ((x,t),y) ∧ s x * p ((x,t),y) ≤ 2*u ∧
    |derivWithin (fun v => s x * p ((x,v),y)) (Icc (0 : ℝ) 1) t| ≤ 2*CX ∧
    |derivWithin (fun v => s x * p ((x,t),v)) (Icc (0 : ℝ) 1) y| ≤ 2*CY ∧
    |derivWithin (fun v => derivWithin (fun w => s x * p ((x,t),w)) (Icc (0 : ℝ) 1) v)
      (Icc (0 : ℝ) 1) y| ≤ 2*CYY
  rw [hinner,derivWithin_const_mul_field (s x),derivWithin_const_mul_field (s x),
    derivWithin_const_mul_field (s x)]
  refine ⟨?_,?_,hmul _ _ h3,hmul _ _ h4,hmul _ _ h5⟩
  · linarith [mul_le_mul_of_nonneg_right (hs x).1 (hl.trans hpb.1)]
  · linarith [mul_le_mul_of_nonneg_right (hs x).2 (hl.trans hpb.1)]

set_option maxHeartbeats 1600000 in
-- path membership, the moving marginal and the two density distances in one context
/-- Under [the anchor conditions of the quantile-derivative example](hyp:hr,hp,hc,hb,hd,hmixed),
for [a bounded measurable function of the control covariates](hyp:hψ,hB,hψB) whose
[reweighting direction is finite, has the reweighted marginal as its projection and is
centred](hyp:hFin,hProj,hCentered), [that direction is a joint perturbation of the model at the
anchor](goal). -/
lemma reweighting_joint_perturbation (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 r : ℝ) (hr : 0 < r)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (ψ : X → ℝ) (B : ℝ) (hψ : Measurable ψ) (hB : 0 < B) (hψB : ∀ x, |ψ x| ≤ B)
    (hFin : FiniteRawDirection ((μX.prod intervalReference).prod intervalReference)
      (μX.prod intervalReference)
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod intervalReference).prod intervalReference))
      (ReferenceDirectionNormComponents.referenceDensityGauge (μX.prod intervalReference))
      (fun o => ψ o.1.1 * eqdAnchorDensity μX P l u CX CY1 CY2 o,
        fun z => ψ z.1 * marginalDensity intervalReference
          (eqdAnchorDensity μX P l u CX CY1 CY2) z))
    (hProj : (((μX.prod intervalReference).prod intervalReference).withDensityᵥ
        (fun o => ψ o.1.1 * eqdAnchorDensity μX P l u CX CY1 CY2 o)).map Prod.fst =
      (μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1 * marginalDensity intervalReference
        (eqdAnchorDensity μX P l u CX CY1 CY2) z))
    (hCentered : RawCentered μX intervalReference intervalReference
      (fun o => ψ o.1.1 * eqdAnchorDensity μX P l u CX CY1 CY2 o,
        fun z => ψ z.1 * marginalDensity intervalReference
          (eqdAnchorDensity μX P l u CX CY1 CY2) z)) :
    Definitions.JointPerturbation ((μX.prod intervalReference).prod intervalReference)
      (μX.prod intervalReference)
      (anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
        (EqdSmoothDomain l u CX CY1 CY2) P (eqdAnchorDensity μX P l u CX CY1 CY2))
      (applicationDensity (μX.prod intervalReference) (fun _ => True))
      (noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
        (EqdSmoothDomain l u CX CY1 CY2) (eqdAnchorDensity μX P l u CX CY1 CY2) r (l/2) (2*u)))
      P (trainingMarginal P)
      (((μX.prod intervalReference).prod intervalReference).withDensityᵥ
        (fun o => ψ o.1.1 * eqdAnchorDensity μX P l u CX CY1 CY2 o))
      ((μX.prod intervalReference).withDensityᵥ (fun z => ψ z.1 * marginalDensity intervalReference
        (eqdAnchorDensity μX P l u CX CY1 CY2) z)) := by
  classical
  let : IsFiniteMeasure intervalReference := by unfold intervalReference; infer_instance
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let g : (X × ℝ) × ℝ → ℝ := fun o => ψ o.1.1 * pa o
  have hpa : RepresentsDensity ν P pa :=
    eqdAnchorDensity_represents μX P p l u CX CY1 CY2 hp hc hb hd hmixed
  have hReg := eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed
  have hHalf : EqdSmoothDomain l u (CX/2) (CY1/2) (CY2/2) pa := hReg.1
  have hPt : ∀ x t y, t ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      l ≤ pa ((x,t),y) ∧ pa ((x,t),y) ≤ u := hReg.2.2.2
  have hFull : EqdSmoothDomain l u CX CY1 CY2 pa :=
    EqdLawPopulationDraft.smooth_domain_full_budgets pa l u CX CY1 CY2 hd.1.le hd.2.1.le
      hd.2.2.1.le hHalf
  have hBoxA := EqdLawPopulationDraft.smooth_ae_box μX pa l u CX CY1 CY2 hFull
  have hSelf : pSel P = pa := by simp [pSel,anchoredApplicationDensity]
  have hGM : Measurable g := hFin.1
  have hGI : Integrable g ν := hFin.2.1
  have hZero : (∫ o, g o ∂ν) = 0 := by
    have h := hCentered.1
    rw [withDensityᵥ_apply hGI MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  refine ⟨AteRawDirectionComponents.finite_gauge_direction_mass_density ν μZ _ hFin
    hCentered.1 hCentered.2,?_⟩
  let D := B * (2*u) + 1
  have hu := hb.2.1
  have hD : 0 < D := by positivity
  let c0 := min (1/(2*(B+1))) (r/D)
  have hc0 : 0 < c0 := lt_min (by positivity) (div_pos hr hD)
  refine ⟨c0,hc0,fun t ht => ?_⟩
  have ht1 : |t| ≤ 1/(2*(B+1)) := ht.trans (min_le_left _ _)
  have ht2 : |t| ≤ r/D := ht.trans (min_le_right _ _)
  have hsR : ∀ x, 1/2 ≤ 1 + t*ψ x ∧ 1 + t*ψ x ≤ 2 := by
    intro x
    have hprod : |t*ψ x| ≤ 1/2 := by
      rw [abs_mul]
      calc |t| * |ψ x| ≤ (1/(2*(B+1))) * (B+1) :=
            mul_le_mul ht1 ((hψB x).trans (by linarith)) (abs_nonneg _) (by positivity)
        _ = 1/2 := by field_simp
    have h := abs_le.mp hprod
    constructor <;> linarith
  have hfun : (fun o : (X × ℝ) × ℝ => pa o + t * g o) = fun o => (1 + t*ψ o.1.1) * pa o := by
    funext o
    change pa o + t * (ψ o.1.1 * pa o) = (1 + t*ψ o.1.1) * pa o
    ring
  have hNonneg : ∀ᵐ o ∂ν, 0 ≤ pa o + t * g o := by
    filter_upwards [hpa.2.1] with o ho
    have h := congrFun hfun o
    change pa o + t * g o = (1 + t*ψ o.1.1) * pa o at h
    rw [h]
    exact mul_nonneg (by linarith [(hsR o.1.1).1]) ho
  obtain ⟨R,hR,hRrep⟩ := EqdFeasibilityComponents.affine_probability ν P pa g hpa hGM hGI hZero t
    hNonneg
  have hSmoothR : EqdSmoothDomain l u CX CY1 CY2 (fun o => pa o + t * g o) := by
    rw [hfun]
    exact scaled_smooth_domain pa (fun x => 1 + t*ψ x) l u CX CY1 CY2 hHalf hPt hb.1.le hsR
  have hDistR : densityDistance ν (fun o => pa o + t * g o) pa ≤ ENNReal.ofReal r := by
    unfold densityDistance
    apply EqdFeasibilityComponents.infty_bound_of_ae_abs
    filter_upwards [hBoxA] with o ho
    change |pa o + t * (ψ o.1.1 * pa o) - pa o| ≤ r
    rw [show pa o + t * (ψ o.1.1 * pa o) - pa o = t * (ψ o.1.1 * pa o) by ring,abs_mul,abs_mul]
    have hpo : |pa o| ≤ 2*u := by
      rw [abs_of_nonneg (by linarith [ho.1,hb.1])]
      exact ho.2
    have h1 : |ψ o.1.1| * |pa o| ≤ B * (2*u) :=
      mul_le_mul (hψB o.1.1) hpo (abs_nonneg _) hB.le
    have h2 : |t| * (|ψ o.1.1| * |pa o|) ≤ (r/D) * D :=
      mul_le_mul ht2 (h1.trans (by change B * (2*u) ≤ B * (2*u) + 1; linarith))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (div_pos hr hD).le
    rw [div_mul_cancel₀ r hD.ne'] at h2
    exact h2
  have hBoxR := EqdLawPopulationDraft.smooth_ae_box μX (fun o => pa o + t * g o) l u CX CY1 CY2
    hSmoothR
  have hRlaws : R ∈ applicationLawClass ν (EqdSmoothDomain l u CX CY1 CY2) pa r (l/2) (2*u) :=
    ⟨fun o => pa o + t * g o,hRrep,hSmoothR,hDistR,hBoxR⟩
  have hQ : (trainingMarginal R : Measure (X × ℝ)).toSignedMeasure =
      (trainingMarginal P : Measure (X × ℝ)).toSignedMeasure +
        t • μZ.withDensityᵥ (fun z => ψ z.1 * marginalDensity intervalReference pa z) := by
    rw [← training_marginal_signed_map R,hR,VectorMeasure.map_add,VectorMeasure.map_smul,
      training_marginal_signed_map]
    exact congrArg (fun K => (trainingMarginal P : Measure (X × ℝ)).toSignedMeasure + t • K) hProj
  have hSelected := EqdLawPopulationDraft.selected_candidate μX P pa hpa l u CX CY1 CY2 r hFull R
    hRlaws
  refine ⟨R,trainingMarginal R,hR,hQ,⟨hRlaws,rfl⟩,?_,?_⟩
  · change densityDistance ν (pSel R) (pSel P) < ⊤
    rw [hSelf]
    exact hSelected.2.2.trans_lt ENNReal.ofReal_lt_top
  · have hMR := EqdLawPopulationDraft.actual_marginal_data μX R (fun o => pa o + t * g o) hRrep
      l u CX CY1 CY2 hSmoothR
    have hMP := EqdLawPopulationDraft.actual_marginal_data μX P pa hpa l u CX CY1 CY2 hFull
    have hqR := ApplicationDensityComponents.application_density_ae μZ (fun _ => True)
      (trainingMarginal R) _ hMR.1
    have hqP := ApplicationDensityComponents.application_density_ae μZ (fun _ => True)
      (trainingMarginal P) _ hMP.1
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2*u))
    unfold densityDistance
    apply EqdFeasibilityComponents.infty_bound_of_ae_abs
    filter_upwards [hqR,hqP,hMR.2,hMP.2] with z h1 h2 h3 h4
    rw [h1,h2,abs_le]
    constructor <;> linarith [h3.1,h3.2,h4.1,h4.2,hb.1]

end Papers.GeneralFunctional.EqdFloorFree
