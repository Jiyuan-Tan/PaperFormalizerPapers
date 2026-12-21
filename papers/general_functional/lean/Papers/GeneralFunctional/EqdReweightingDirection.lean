module

public import Papers.GeneralFunctional.EqdReweightingPath
public import Papers.GeneralFunctional.FiberReweightingGeneral

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdFloorFree
open AEGeneration ConditionalMeanMultiplier

variable {X : Type*} [MeasurableSpace X]

/-- Conditional mean of the weighted dose derivative of the fitted quantile, given the controls. -/
noncomputable def conditionalQuantileDerivative (p : (X × ℝ) × ℝ → ℝ)
    (q : ℝ) (w : X × ℝ → ℝ) : X → ℝ :=
  condMean intervalReference (marginalDensity intervalReference p)
    (fun z => eqdLinearMap w z (Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) p))

private lemma gamma_scale (x : X) (h : ℝ × ℝ → ℝ) (q t s : ℝ) (hs : s ≠ 0) :
    eqdGammaSlice x (fun v => s * h v) q t = eqdGammaSlice x h q t := by
  unfold eqdGammaSlice
  congr 1
  funext y
  simp only [intervalIntegral.integral_const_mul, mul_div_mul_left _ _ hs]

private lemma alpha_scale (x : X) (w : X × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (k k' : ℝ → ℝ)
    (q t s : ℝ) (hs : s ≠ 0) :
    eqdAlphaSlice q w x (fun v => s * h v) k' t = eqdAlphaSlice q w x h k t := by
  unfold eqdAlphaSlice
  rw [gamma_scale x h q t s hs]
  simp only [intervalIntegral.integral_const_mul, mul_left_comm (w _)]
  rw [derivWithin_const_mul_field s, mul_div_mul_left _ _ hs]

set_option maxHeartbeats 1600000 in
lemma eqd_reweighting_direction (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (w : X × ℝ → ℝ) (l u CX CY1 CY2 r W CW q : ℝ)
    (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalQuantileDerivative p q w x = c) :
    let μ := (μX.prod intervalReference).prod intervalReference
    let ν := μX.prod intervalReference
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let model := noShiftLocalModel (applicationLawClass μ (EqdSmoothDomain l u CX CY1 CY2)
      pa r (l/2) (2*u))
    AEParametricRatePreserving.NuisancePreservingParametricDirection μX intervalReference
      intervalReference (anchoredApplicationDensity μ (EqdSmoothDomain l u CX CY1 CY2) P pa)
      (applicationDensity ν (fun _ => True)) P (trainingMarginal P)
      (ReferenceDirectionNormComponents.referenceDensityGauge μ)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w)
      (fun R _ => Definitions.EqdTarget μX R q w) model := by
  classical
  letI : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  intro μ ν pa model
  let sel := anchoredApplicationDensity μ (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity ν (fun _ => True)
  let γ := fun (d : (X × ℝ) × ℝ → ℝ) => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) d
  let F := fun z => eqdLinearMap w z (γ pa)
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX P p l u CX CY1 CY2 r
    hp hc hb hd hmixed
  have hpa : RepresentsDensity μ P pa := hData.1
  have hs : EqdSmoothDomain l u CX CY1 CY2 pa := hData.2.1
  have hself : sel P = pa := by simp [sel,anchoredApplicationDensity]
  have hpick (R : ProbabilityMeasure ((X × ℝ) × ℝ)) (Q : ProbabilityMeasure (X × ℝ))
      (hRQ : (R,Q) ∈ model) := EqdLawPopulationDraft.selected_candidate μX P pa hpa
        l u CX CY1 CY2 r hs R hRQ.1
  have hRep : ∀ R Q, (R,Q) ∈ model → RepresentsDensity μ R (sel R) ∧
      RepresentsDensity ν Q (qSel Q) := by
    intro R Q hRQ
    have hP := (hpick R Q hRQ).1
    have hM := GeneralUpperBiasComponents.marginal_represents ν intervalReference R (sel R) hP
    refine ⟨hP,?_⟩
    rw [show Q = trainingMarginal R from hRQ.2]
    exact ApplicationDensityComponents.application_density_represents ν _ _ _ hM
  have hmem (d : (X × ℝ) × ℝ → ℝ) (hm : Measurable d) (h : EqdSmoothDomain l u CX CY1 CY2 d) :=
    EqdTestDomainDraft.candidate_gamma_mem_domain d hm l u CX CY1 CY2 q h hb.1 hd.1.le hq
  have hγ := hmem pa hpa.1 hs
  obtain ⟨B,hB,hBound⟩ := hγ.2.2
  have hFM : Measurable F := by
    have hD := EqdAuxiliaryMeasurableDraft.closed_interval_deriv_measurable (γ pa) hγ.1 hγ.2.1
    have hW : Measurable (fun z : X × ℝ => w (z.1,EqdPopulationDraft.doseClamp z.2)) := hwm.comp (measurable_fst.prodMk (EqdPopulationDraft.dose_clamp_measurable.comp measurable_snd))
    convert hW.mul hD using 1
    funext z
    by_cases hz : z.2 ∈ Icc (0 : ℝ) 1
    · simp [F,eqdLinearMap,EqdPopulationDraft.dose_clamp_eq hz,Function.comp_def]
    · simp [F,eqdLinearMap,derivWithin_zero_of_notMem_closure (by simpa using hz :
          z.2 ∉ closure (Icc (0 : ℝ) 1))]
  have hFB : ∀ z, |F z| ≤ W*B := by
    intro z
    by_cases hz : z.2 ∈ Icc (0 : ℝ) 1
    · change |w z * _| ≤ _
      rw [abs_mul]
      exact mul_le_mul ((hw.2.2 z.1).2 z.2 hz).1 (hBound z.1 z.2 hz).2 (abs_nonneg _) hw.1
    · simp [F,eqdLinearMap,derivWithin_zero_of_notMem_closure (by simpa using hz :
          z.2 ∉ closure (Icc (0 : ℝ) 1)),mul_nonneg hw.1 hB]
  -- Clip only the version used to construct the multiplier. Every physical section is preserved.
  let d := fun o => max l (min u (pa o))
  have hpt := (eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed).2.2.2
  have hlu : l ≤ u := by
    let x : X := Classical.choice (nonempty_of_isProbabilityMeasure μX)
    have h := hpt x 0 0 (by constructor <;> norm_num) (by constructor <;> norm_num)
    exact h.1.trans h.2
  have hdB (o) : l ≤ d o ∧ d o ≤ u := ⟨le_max_left _ _,max_le hlu (min_le_left _ _)⟩
  have hdM : Measurable d := measurable_const.max (measurable_const.min hpa.1)
  have heq (x : X) (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      d ((x,t),y) = pa ((x,t),y) := by
    have h := hpt x t y ht hy
    exact (show max l (min u (pa ((x,t),y))) = _ by rw [min_eq_right h.2,max_eq_right h.1])
  have hI : ∀ᵐ t ∂intervalReference, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hZI : ∀ᵐ z ∂ν, z.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := μX) (ν := intervalReference)).ae hI
  have hdEq : d =ᵐ[μ] pa := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := intervalReference)).ae hZI,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := intervalReference)).ae hI] with o ht hy
    exact heq _ _ _ ht hy
  have hdp : RepresentsDensity μ P d := 
    ParametricPathComponents.represents_density_congr_ae μ P pa d hpa hdM hdEq
  let k := marginalDensity intervalReference d
  have hkb (z) : l ≤ k z ∧ k z ≤ u := by
    have hi : Integrable (fun y => d (z,y)) intervalReference :=
      Integrable.of_bound ((hdM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        u (ae_of_all _ fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hb.1.le.trans (hdB _).1)]
                                   exact (hdB _).2)
    constructor
    · simpa [k,marginalDensity] using integral_mono (integrable_const l) hi (fun y => (hdB (z,y)).1)
    · simpa [k,marginalDensity] using integral_mono hi (integrable_const u) (fun y => (hdB (z,y)).2)
  have hkPhys (x : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      k (x,t) = marginalDensity intervalReference pa (x,t) :=
    integral_congr_ae (hI.mono (fun y hy => heq x t y ht hy))
  have hNon : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, condMean intervalReference k F x = c := by
    rintro ⟨c,h⟩
    apply hNonconst
    refine ⟨c,?_⟩
    have hPhys := EqdAnchorNondegeneracyDraft.anchor_physical_square_ae μX P p l u CX CY1 CY2
      hp hc hb hd hmixed
    filter_upwards [h,hPhys] with x hx hxp
    have hgam : EqOn (fun t => γ p (x,t)) (fun t => γ pa (x,t)) (Icc (0 : ℝ) 1) :=
      fun t ht => (EqdPresentationSlicesDraft.physical_nuisance_sections_equal pa p
        (fun _ => 0) (fun _ => 0) w q hq x hxp t ht).1
    have hk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : marginalDensity intervalReference p (x,t) = k (x,t) :=
      (integral_congr_ae (hI.mono fun y hy => hxp t ht y hy)).trans (hkPhys x t ht).symm
    rw [← hx]
    unfold conditionalQuantileDerivative condMean
    congr 1
    · refine integral_congr_ae (hI.mono ?_)
      intro t ht
      change (w (x,t) * derivWithin (fun v => γ p (x,v)) (Icc 0 1) t) *
        marginalDensity intervalReference p (x,t) =
        (w (x,t) * derivWithin (fun v => γ pa (x,v)) (Icc 0 1) t) * k (x,t)
      rw [hk t ht,derivWithin_congr hgam (hgam ht)]
    · exact integral_congr_ae (hI.mono hk)
  apply FiberReweightingGeneral.reweighting_direction_of_bounded_anchor μX intervalReference
    intervalReference (NeZero.ne _) sel model P d l u hb.1 hb.2.1 hdp
    (by rw [hself]; exact hdEq) (fun o => by
      rw [abs_of_nonneg (hb.1.le.trans (hdB o).1)]; exact (hdB o).2) hkb
    ⟨hData.2.2,rfl⟩ hRep _ _ _ F (W*B) hFM hFB hNon
  · intro ψ C hψ hC hψB
    dsimp only
    intro hfin hproj hcenter
    have hg : (fun o => ψ o.1.1 * d o) =ᵐ[μ] fun o => ψ o.1.1 * pa o :=
      hdEq.mono fun _ h => congrArg (_ * ·) h
    have hk' : (fun z => ψ z.1 * k z) =ᵐ[ν] fun z => ψ z.1 * marginalDensity intervalReference pa z :=
      hZI.mono fun z ht => congrArg (_ * ·) (hkPhys z.1 z.2 ht)
    have eg := WithDensityᵥEq.congr_ae hg
    have ek := WithDensityᵥEq.congr_ae hk'
    rw [eg,ek]
    apply reweighting_joint_perturbation μX P p l u CX CY1 CY2 r hr hp hc hb hd hmixed ψ C hψ hC hψB
    · refine ⟨(hψ.comp measurable_fst.fst).mul hpa.1,hfin.2.1.congr hg,
        (hψ.comp measurable_fst).mul (GeneralUpperBiasComponents.marginal_represents ν
          intervalReference P pa hpa).1,hfin.2.2.2.1.congr hk',?_⟩
      rw [← eg,← ek]; exact hfin.2.2.2.2
    · rw [← eg,← ek]; exact hproj
    · unfold RawCentered; rw [← eg,← ek]; exact hcenter
  · intro s _ hsPos R Q hRQ hsP _
    rw [hself] at hsP
    let sp := fun o : (X × ℝ) × ℝ => s o.1.1 * pa o
    have hR := (hpick R Q hRQ).2.1
    have hPhys := EqdAnchorNondegeneracyDraft.separately_continuous_physical_square_ae μX (sel R) sp
      (fun x y hy => ((hR x).1 y hy).continuousOn)
      (fun x t ht => ((hR x).2.1 t ht).continuousOn)
      (fun x y hy => (continuousOn_const (c := s x)).mul (((hs x).1 y hy).continuousOn))
      (fun x t ht => (continuousOn_const (c := s x)).mul (((hs x).2.1 t ht).continuousOn)) hsP
    have h := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hPhys
    rw [hself]
    constructor <;> filter_upwards [h,hZI] with z hz ht
    · exact (EqdPresentationSlicesDraft.physical_nuisance_sections_equal sp (sel R)
        (qSel Q) (qSel Q) w q hq z.1 hz z.2 ht).1.trans
          (gamma_scale z.1 (fun ty : ℝ × ℝ => pa ((z.1,ty.1),ty.2))
            q z.2 (s z.1) (hsPos z.1).ne')
    · exact (EqdPresentationSlicesDraft.physical_nuisance_sections_equal sp (sel R)
        (qSel Q) (qSel Q) w q hq z.1 hz z.2 ht).2.trans
          (alpha_scale z.1 w (fun ty : ℝ × ℝ => pa ((z.1,ty.1),ty.2))
            (fun t => qSel (trainingMarginal P) (z.1,t)) (fun t => qSel Q (z.1,t))
            q z.2 (s z.1) (hsPos z.1).ne')
  · intro R Q hRQ hEq
    rw [hself] at hEq
    have hTarget := EqdWeakTargetDraft.original_model_actual_target_agreement μX P pa hpa w l u
      CX CY1 CY2 r W CW q hs hb.1 hd.1.le hw hwm hq (R,Q) hRQ
    refine hTarget.trans (integral_congr_ae ?_)
    have hQ := (hRep R Q hRQ).2
    have hAC : (Q : Measure (X × ℝ)) ≪ ν := by
      rw [← hQ.2.2]; exact withDensity_absolutelyContinuous _ _
    apply hAC.ae_le
    have hR := hpick R Q hRQ
    have hReg := hmem (sel R) hR.1.1 hR.2.1
    have hFib := Measure.ae_ae_of_ae_prod hEq
    have hAll := (Measure.quasiMeasurePreserving_fst (μ := μX) (ν := intervalReference)).ae hFib
    filter_upwards [hAll,hZI] with z hz ht
    have he : EqOn (fun t => γ (sel R) (z.1,t)) (fun t => γ pa (z.1,t)) (Icc (0 : ℝ) 1) :=
      Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hz
        (hReg.2.1 z.1).continuousOn (hγ.2.1 z.1).continuousOn
    exact congrArg (w z * ·) (derivWithin_congr he (he ht))

end Papers.GeneralFunctional.EqdFloorFree
