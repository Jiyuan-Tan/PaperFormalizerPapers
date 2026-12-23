module

public import Papers.GeneralFunctional.EqdReweightingDirection
public import Papers.GeneralFunctional.Helpers.Case2QuadraticOnlyStrict
public import Papers.GeneralFunctional.Helpers.ParametricRatePreservingStrict
public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.EqdFloorFree
open AEGeneration

set_option maxHeartbeats 3200000 in
lemma smooth_lower_rate_all_radii {X : Type*} [MeasurableSpace X]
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
      (EqdSmoothDomain l u CX CY1 CY2) pa r (l/2) (2*u))
    let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
    let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
    ConcreteLowerRateAllRadii (fun R _ => Definitions.EqdTarget μX R q w) γ α model P (trainingMarginal P)
      ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true := by
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX P l u CX CY1 CY2
  let ν := (μX.prod intervalReference).prod intervalReference
  let μZ := μX.prod intervalReference
  let M := eqdSliceClass l u CX CY1 CY2
  let pSel := anchoredApplicationDensity ν (EqdSmoothDomain l u CX CY1 CY2) P pa
  let qSel := applicationDensity μZ (fun _ => True)
  let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel R)
  let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel R) (qSel S)
  let χA := fun R (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX R q w
  let χI := Definitions.CsTargetFunctional (eqdLinearMap w) γ
  let model := noShiftLocalModel (applicationLawClass ν (EqdSmoothDomain l u CX CY1 CY2) pa r (l/2) (2*u))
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
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX intervalReference intervalReference M model
      PQ.1 PQ.2 (pSel PQ.1) (qSel PQ.2) := by
    intro PQ hPQ
    have hP := EqdLawPopulationDraft.selected_candidate μX P pa hpa l u CX CY1 CY2 r hs PQ.1 hPQ.1
    have hMarg := GeneralUpperBiasComponents.marginal_represents μZ intervalReference PQ.1 (pSel PQ.1) hP.1
    have hQ : RepresentsDensity μZ PQ.2 (qSel PQ.2) := by
      rw [hPQ.2]
      exact ApplicationDensityComponents.application_density_represents μZ (fun _ => True) (trainingMarginal PQ.1) _ hMarg
    exact EqdModulatedRectanglesDraft.raw_smooth_admissible μX model PQ.1 PQ.2 (pSel PQ.1) (qSel PQ.2)
      l u CX CY1 CY2 hb.1 hPQ hP.1 hQ hP.2.1
  have hModelEq : feasibleModel μX intervalReference intervalReference M pSel qSel coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX intervalReference intervalReference M model pSel qSel hAll
  have hFrame := EqdFrameworkDraft.original_application_framework μX P p l u CX CY1 CY2 W CW q r w hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,hChi,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hMixedCurv,hParam,hMod,hPure,_hScore⟩ := hFrame
  have hEq : ∀ PQ ∈ model,χI PQ.1 PQ.2=χA PQ.1 PQ.2 := fun PQ hPQ => (hChi PQ hPQ).symm
  have hIntegralC2 := DsTargetRegularityComponents.target_C2_congr_on_model μX intervalReference intervalReference M model
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg χI χA hEq hTargetC2
  have hIntegralHess := FrameworkTargetCongruenceDraft.hessian_on_model μX intervalReference intervalReference M model χI χA
    (pSel P) (qSel (trainingMarginal P)) normG normK rReg ct Lχ₂ Lχ₃ hEq hHessian
  have hDirsA : Assumptions.MainDirectionsWith μX intervalReference intervalReference M model P (trainingMarginal P)
      pSel qSel (pSel P) (qSel (trainingMarginal P)) normG normK χA (fun x h => eqdGammaSlice x h q) (eqdAlphaSlice q w) true true :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hMixedCurv,hParam,(fun _ => hMod),hPure⟩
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
  have hFloor := EqdRateDraft.original_smooth_lower_rate μX P p l u CX CY1 CY2 W CW q r w
    hr hq hp hc hb hd hmixed hw hwm hwb hAlpha hCurv hnondeg ξ 1 hξ one_pos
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

/-- The floor-free quantile-derivative bound on the smooth and weak classes. -/
theorem EqdPinnedAllRadii {X : Type*} [MeasurableSpace X]
    (K : ℕ) (hK : Assumptions.EqdDimensionSlicing K)
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × ℝ) × ℝ)) (phat : (X × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : X × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : Assumptions.EqdWeightSmoothBounded w W CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1, t), o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1, y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1, v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Assumptions.EqdSlicingNondegeneracy μX)
    (hnonzero : Assumptions.EqdAlphaNonzero μX phat q w)
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ) (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μX, conditionalQuantileDerivative phat q w x = c) :
    let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let r := l / 4
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l / 2) (2 * u)
    let model := noShiftLocalModel smooth
    let χ := fun P (_Q : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
    let γ := fun R => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p R)
    let α := fun R S => Definitions.selectedAlpha (eqdAlphaSlice q w) (p R) (qdens S)
    ConcreteLowerRateAllRadii χ γ α model Phat (trainingMarginal Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true ∧
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun n => (εγ n : ℝ)) (fun n => (εα n : ℝ)) → ∃ n₀ : ℕ,
      ∀ n ≥ n₀, 0 < n →
        ENNReal.ofReal (C * ((εγ n : ℝ) ^ 2 + (εγ n : ℝ) * (εα n : ℝ) + (Real.sqrt n)⁻¹)) ≤
          csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ n
            (noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂
              (εγ n) (εα n))) := by
  classical
  let : IsProbabilityMeasure intervalReference := by constructor; simp [intervalReference]
  dsimp only
  let pa := eqdAnchorDensity μX Phat l u CX CY₁ CY₂
  let r := l/4
  have hr : 0 < r := div_pos hb.1 (by norm_num)
  let pSel := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
    (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
  let qSel := applicationDensity (μX.prod intervalReference) (fun _ => True)
  let smooth := applicationLawClass ((μX.prod intervalReference).prod intervalReference)
    (EqdSmoothDomain l u CX CY₁ CY₂) pa r (l/2) (2*u)
  let model := noShiftLocalModel smooth
  let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (pSel P)
  let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (pSel P) (qSel Q)
  let χ := fun P (_ : ProbabilityMeasure (X × ℝ)) => Definitions.EqdTarget μX P q w
  have hData := EqdLawPopulationDraft.original_anchor_in_smooth_laws μX Phat phat l u CX CY₁ CY₂ r hp hc hb hd hmixed
  have hpa := hData.1
  have hs := hData.2.1
  have hSmooth := smooth_lower_rate_all_radii μX Phat phat l u CX CY₁ CY₂ W CW q r w
    hr hq hp hc hb hd hmixed hw hwmeas hboundary hnonzero hcurvature hnondeg ξ hξ hNonconst
  refine ⟨hSmooth,?_⟩
  obtain ⟨C,hC,hRate⟩ := hSmooth
  refine ⟨C,hC,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hN
  have hBound := hLarge n hn hN
  let small := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
  let large := noShiftLocalModel (eqdUncertaintyClass μX Phat pa q w r l u CX CY₁ CY₂ (εγ n) (εα n))
  have hSub : small ⊆ large := EqdWeakClassDraft.smooth_fitted_subset_weak μX Phat pa hpa w l u CX CY₁ CY₂ W CW q r hs hb.1 hq hw hwmeas (εγ n) (εα n)
  have hMono : csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n small ≤
      csRiskAt χ ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ n large := by
    simp only [csRiskAt,dif_pos hN]
    exact MainRateComponents.cs_minimax_mono_class χ n hN ξ _ small large hSub
  apply le_trans _ hMono
  simpa only [ite_true,add_comm ((εγ n : ℝ)*(εα n : ℝ)) ((εγ n : ℝ)^2)] using hBound


end Papers.GeneralFunctional.EqdFloorFree
