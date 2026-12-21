module
public import Papers.GeneralFunctional.RevisedEqdRates

/-! The all-radii EQD proof on the paper's joint-continuity slice class.
Only the density-domain membership checks differ from the existing reweighting
proof. The statistical experiment, radius terms and nuisance selectors remain
the same. Original proof bodies remain in their original modules. -/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedEqd.EqdJointAllRadii
open Papers.GeneralFunctional.AEGeneration
open Papers.GeneralFunctional.RevisedEqd.AEGeneration
open Papers.GeneralFunctional.EqdFloorFree
open Papers.GeneralFunctional.RevisedEqd.EqdFloorFree
open Papers.GeneralFunctional.EqdJointFamilyBridge
open Papers.GeneralFunctional.RevisedEqd.EqdJointFamilyBridge
open AEParametricRatePreserving ConditionalMeanMultiplier
variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 3200000 in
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
        (jointSmoothDensityDomain l u CX CY1 CY2) (eqdAnchorDensity μX P l u CX CY1 CY2) r (l/2) (2*u)))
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
  have hRlaws : R ∈ applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u) :=
    by
      refine ⟨fun o => pa o + t * g o,hRrep,⟨hSmoothR,?_⟩,hDistR,hBoxR⟩
      intro x
      rw [hfun]
      exact physical_joint_const_mul _ (1+t*ψ x)
        (anchor_joint_regularity pa l u (CX/2) (CY1/2) (CY2/2) hHalf hReg.2.2.1 x)
  have hQ : (trainingMarginal R : Measure (X × ℝ)).toSignedMeasure =
      (trainingMarginal P : Measure (X × ℝ)).toSignedMeasure +
        t • μZ.withDensityᵥ (fun z => ψ z.1 * marginalDensity intervalReference pa z) := by
    rw [← training_marginal_signed_map R,hR,VectorMeasure.map_add,VectorMeasure.map_smul,
      training_marginal_signed_map]
    exact congrArg (fun K => (trainingMarginal P : Measure (X × ℝ)).toSignedMeasure + t • K) hProj
  have hSelected := EqdLawPopulationDraft.selected_candidate μX P pa hpa l u CX CY1 CY2 r hFull R
    (joint_application_laws_subset_existing μX l u CX CY1 CY2 r pa hRlaws)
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

set_option maxHeartbeats 3200000 in
private lemma gamma_scale (x : X) (h : ℝ × ℝ → ℝ) (q t s : ℝ) (hs : s ≠ 0) :
    eqdGammaSlice x (fun v => s * h v) q t = eqdGammaSlice x h q t := by
  unfold eqdGammaSlice
  congr 1
  funext y
  simp only [intervalIntegral.integral_const_mul, mul_div_mul_left _ _ hs]

set_option maxHeartbeats 3200000 in
private lemma alpha_scale (x : X) (w : X × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (k k' : ℝ → ℝ)
    (q t s : ℝ) (hs : s ≠ 0) :
    eqdAlphaSlice q w x (fun v => s * h v) k' t = eqdAlphaSlice q w x h k t := by
  unfold eqdAlphaSlice
  rw [gamma_scale x h q t s hs]
  simp only [intervalIntegral.integral_const_mul, mul_left_comm (w _)]
  rw [derivWithin_const_mul_field s, mul_div_mul_left _ _ hs]

set_option maxHeartbeats 3200000 in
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
    let model := noShiftLocalModel (applicationLawClass μ (jointSmoothDensityDomain l u CX CY1 CY2)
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
  have hMixed := (eqdAnchorDensity_regular μX P p l u CX CY1 CY2 hp hc hb hd hmixed).2.2.1
  have hJoint : jointSmoothDensityDomain l u CX CY1 CY2 pa :=
    ⟨hs, anchor_joint_regularity pa l u CX CY1 CY2 hs hMixed⟩
  have hAnchor : P ∈ applicationLawClass μ (jointSmoothDensityDomain l u CX CY1 CY2)
      pa r (l/2) (2*u) := by
    refine ⟨pa,hpa,hJoint,?_,EqdLawPopulationDraft.smooth_ae_box μX pa l u CX CY1 CY2 hs⟩
    change eLpNorm (fun o => pa o-pa o) ⊤ μ ≤ _
    simp only [sub_self]
    change eLpNorm (0 : (X × ℝ) × ℝ → ℝ) ⊤ μ ≤ _
    rw [eLpNorm_zero]
    exact bot_le
  have hself : sel P = pa := by simp [sel,anchoredApplicationDensity]
  have hpick (R : ProbabilityMeasure ((X × ℝ) × ℝ)) (Q : ProbabilityMeasure (X × ℝ))
      (hRQ : (R,Q) ∈ model) := EqdLawPopulationDraft.selected_candidate μX P pa hpa
        l u CX CY1 CY2 r hs R
          (joint_application_laws_subset_existing μX l u CX CY1 CY2 r pa hRQ.1)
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
    ⟨hAnchor,rfl⟩ hRep _ _ _ F (W*B) hFM hFB hNon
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
      CX CY1 CY2 r W CW q hs hb.1 hd.1.le hw hwm hq (R,Q)
      ⟨joint_application_laws_subset_existing μX l u CX CY1 CY2 r pa hRQ.1,hRQ.2⟩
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

set_option maxHeartbeats 3200000 in
lemma joint_lower_rate_all_radii {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure ((X × ℝ) × ℝ)) (p : (X × ℝ) × ℝ → ℝ)
    (l u CX CY1 CY2 W CW q r : ℝ) (w : X × ℝ → ℝ) (hr : 0 < r) (hq : 0 < q ∧ q < 1)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) P p)
    (hc : Assumptions.EqdDensityDifferentiability p) (hb : Assumptions.EqdDensityBounds μX p l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX p CX CY1 CY2)
    (hmixed : Assumptions.EqdDensityMixedDerivatives p)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW) (hwm : Assumptions.EqdWeightJointMeasurable w)
    (hwb : Assumptions.EqdWeightBoundary w) (hAlpha : Assumptions.EqdAlphaNonzero μX p q w)
    (hCurv : Assumptions.EqdCurvatureMass μX p q w)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalQuantileDerivative p q w x = c) :
    let pa := eqdAnchorDensity μX P l u CX CY1 CY2
    let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY1 CY2) P pa
    let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let model := noShiftLocalModel (applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
    let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
    ConcreteLowerRateAllRadii (fun R _ => Definitions.EqdTarget μX R q w) γ α model P (trainingMarginal P)
      ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true := by
  classical
  have hCurvatureMass := hCurv
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let M := jointSmoothSliceClass l u CX CY1 CY2
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
  let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
  let χA := fun R (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX R q w
  let χI := Definitions.CsTargetFunctional (eqdLinearMap w) γ
  let model := noShiftLocalModel (applicationLawClass ν (jointSmoothDensityDomain l u CX CY1 CY2) pa r (l/2) (2*u))
  let coupling := fun R S => (R,S) ∈ model
  let ρ := fun o : (X × ℝ) × ℝ => fun a => (if o.2 < a then (1 : ℝ) else 0)-q
  let νρ := fun R => conditionalScoreDerivative intervalReference (pSel R) ρ (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass μZ (γ R)
  let αC := fun R S => selectedFunctionClass μZ (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass intervalReference (eqdGammaSlice x h q)
  let Γα := fun (x : X) h k => selectedFunctionClass intervalReference (eqdAlphaSlice q w x h k)
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX P p l u CX CY1 CY2 r hp hc hb hd hmixed
  have hpa : RepresentsDensity ν P pa := hData.1
  have hs : EqdSmoothDomain l u CX CY1 CY2 pa := hData.2.1
  have hLawSubset := joint_application_laws_subset_existing μX l u CX CY1 CY2 r pa
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference intervalReference M model
      PQ.1 PQ.2 (pSel PQ.1) (qSel PQ.2) := by
    intro PQ hPQ
    have hP := EqdLawPopulationDraft.selected_candidate μX P pa hpa l u CX CY1 CY2 r hs PQ.1
      (hLawSubset hPQ.1)
    have hMarg := GeneralUpperBiasComponents.marginal_represents μZ intervalReference PQ.1 (pSel PQ.1) hP.1
    have hQ : RepresentsDensity μZ PQ.2 (qSel PQ.2) := by
      rw [hPQ.2]
      exact ApplicationDensityComponents.application_density_represents μZ (fun _ => True) (trainingMarginal PQ.1) _ hMarg
    have hOldRaw := EqdModulatedRectanglesDraft.raw_smooth_admissible μX model PQ.1 PQ.2
      (pSel PQ.1) (qSel PQ.2) l u CX CY1 CY2 hb.1 hPQ hP.1 hQ hP.2.1
    obtain ⟨f,hfRep,hfJoint,_hfDistance,_hfBox⟩ := hPQ.1
    have hEq : pSel PQ.1 =ᵐ[ν] f :=
      (ApplicationDensityComponents.density_rn_toReal_ae ν PQ.1 (pSel PQ.1) hP.1).symm.trans
        (ApplicationDensityComponents.density_rn_toReal_ae ν PQ.1 f hfRep)
    have hSelectedFibres : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY1 CY2
        (fun o : (Unit × ℝ) × ℝ => pSel PQ.1 ((x,o.1.2),o.2)) :=
      ae_of_all _ (fun x _unit => hP.2.1 x)
    have hActualFibres : ∀ᵐ x ∂μX, EqdSmoothDomain l u CX CY1 CY2
        (fun o : (Unit × ℝ) × ℝ => f ((x,o.1.2),o.2)) :=
      ae_of_all _ (fun x _unit => hfJoint.1 x)
    have hSelectedJoint := old_selector_joint_on_ae_fibres μX (pSel PQ.1) f l u CX CY1 CY2
      hSelectedFibres hActualFibres hEq (ae_of_all _ hfJoint.2)
    refine ⟨hOldRaw.1,hOldRaw.2.1,hOldRaw.2.2.1,?_⟩
    filter_upwards [hOldRaw.2.2.2,hSelectedJoint] with x hx hJoint
    exact ⟨⟨hx.1,hJoint⟩,hx.2⟩
  have hModelEq : feasibleModel μX intervalReference intervalReference M pSel qSel coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference intervalReference M model pSel qSel hAll
  have hFrame := original_joint_application_framework μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,hChi,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,_hScore⟩ := hFrame
  have hEq : ∀ PQ ∈ model,χI PQ.1 PQ.2=χA PQ.1 PQ.2 := fun PQ hPQ => (hChi PQ hPQ).symm
  have hIntegralC2 := DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference intervalReference M model
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg χI χA hEq hTargetC2
  have hIntegralHess := FrameworkTargetCongruenceDraft.hessian_on_model μX intervalReference intervalReference M model χI χA
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg ct Lχ₂ Lχ₃ hEq hHessian
  have hDirsA : Assumptions.MainDirectionsWith μX intervalReference intervalReference M model P (trainingMarginal P)
      pSel qSel (pSel P) (qSel (trainingMarginal P)) normG normK χA (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true true :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hDirsI := FrameworkTargetCongruenceDraft.directions_on_model μX intervalReference intervalReference M model χI χA
    P (trainingMarginal P) pSel qSel (pSel P) (qSel (trainingMarginal P)) normG normK
    (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true hEq hDirsA
  have hSelf : pSel P=pa := by simp [pSel,anchoredApplicationDensity]
  have hMarg := EqdLawPopulationDraft.actual_marginal_data μX P pa hpa l u CX CY1 CY2 hs
  have hQ := ApplicationDensityComponents.application_density_represents μZ (fun _ => True) (trainingMarginal P) _ hMarg.1
  have hQeq := ApplicationDensityComponents.application_density_ae μZ (fun _ => True) (trainingMarginal P) _ hMarg.1
  have hDensity : Assumptions.DensityBounded ν μZ P (trainingMarginal P) (pSel P) (qSel (trainingMarginal P)) := by
    rw [hSelf]
    refine ⟨l/2,max (l/2) (2*u),hpa,hQ,half_pos hb.1,le_max_left _ _,?_,?_⟩
    · exact (EqdLawPopulationDraft.smooth_ae_box μX pa l u CX CY1 CY2 hs).mono fun _ hx => ⟨hx.1,hx.2.trans (le_max_right _ _)⟩
    · filter_upwards [hQeq,hMarg.2] with z hz hbz
      have hz' : qSel (trainingMarginal P) z=eqdMarginal pa z := hz
      rw [hz']
      exact ⟨hbz.1,hbz.2.trans (le_max_right _ _)⟩
  have hNontriv : Assumptions.CondSpaceNontrivial μX := Classical.choice hnondeg.2
  have hQuad := Case2QuadraticOnlyStrict.MainQuadraticOnly
    (μ₁ := μX) (μ₂ := intervalReference) (μW := intervalReference)
    (M := M) (p := pSel) (q := qSel) (coupling := coupling) (Phat := P) (Qhat := trainingMarginal P)
    (normG := normG) (normK := normK) (m₁ := eqdLinearMap w) (ρ := ρ)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := fun x h => eqdGammaSlice x h q) (valueα := eqdAlphaSlice q w)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontriv) (h_convex := hConv)
    (h_slice := by simpa only [hModelEq] using hSlice)
    (h_riesz := by simpa only [hModelEq] using hRiesz)
    (h_integrable := by simpa only [hModelEq] using hInt)
    (h_representation := by simpa only [hModelEq] using hRep)
    (h_dominated := by simpa only [hModelEq] using hDom)
    (h_neighborhood := hNeigh)
    (h_nuisanceC2 := by simpa only [hModelEq] using hC2)
    (h_nuisanceBounds := by simpa only [hModelEq] using hBounds)
    (h_remainder := by simpa only [hModelEq] using hTaylor)
    (h_change := by simpa only [hModelEq] using hChange)
    (h_targetC2 := by simpa only [hModelEq] using hIntegralC2)
    (h_hessian := by simpa only [hModelEq] using hIntegralHess)
    (h_directions := by simpa only [hModelEq] using hDirsI)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ)
  simp only [hModelEq] at hQuad
  have hFloor := Papers.GeneralFunctional.RevisedEqd.EqdJointFamilyBridge.original_joint_smooth_lower_rate μX P p l u CX CY1 CY2 W CW q r w
    hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurvatureMass hnondeg ξ 1 hξ one_pos
  have hDir := eqd_reweighting_direction μX P p w l u CX CY1 CY2 r W CW q hr hq hp hc hb hd
    hmixed hw hwm hNonconst
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := intervalReference) (μW := intervalReference)
    (M := M) (p := pSel) (q := qSel) (coupling := coupling) (Phat := P) (Qhat := trainingMarginal P)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge μZ)
    (valueγ := fun x h => eqdGammaSlice x h q) (valueα := eqdAlphaSlice q w) (ξ := ξ) (χ := χA)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν)
    (h_normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm μZ)
    (h_convex := hConv) (h_density := hDensity)
    (h_parametric := by simpa only [hModelEq] using hDir)
    (h_quantile := hξ)
    (h_meas := by
      intro R S hRS
      rw [hModelEq] at hRS
      exact hOwner.selected_measurable R S (hAll (R,S) hRS))
  simp only [hModelEq] at hRoot
  apply ConcreteFloorFree.all_radii_of_floor_root_and_quadratic χA γ α model P (trainingMarginal P)
    ξ 1 _ one_pos hFloor hRoot
  obtain ⟨C,hC,hRate⟩ := hQuad
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N,hN⟩ := hRate εγ εα hV
  refine ⟨N,fun n hn hpos => ?_⟩
  have he := AttRateTransportComponents.cs_minimax_congr_on_class χI χA n hpos ξ
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
    (fittedUncertaintyClass model γ α (γ P) (α P (trainingMarginal P)) (εγ n) (εα n))
    (fun PQ hPQ => hEq PQ hPQ.1)
  exact (hN n hn hpos).trans he.le

end Papers.GeneralFunctional.RevisedEqd.EqdJointAllRadii
