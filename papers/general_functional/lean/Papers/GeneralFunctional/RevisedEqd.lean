module
public import Papers.GeneralFunctional.RevisedEqdJointAllRadii
public import Papers.GeneralFunctional.RevisedRateTransport

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.RevisedExamples

lemma eqd_alpha_nonzero_of_curvature {X : Type*} [MeasurableSpace X]
    (μX : Measure X) (p : (X × ℝ) × ℝ → ℝ) (q : ℝ) (w : X × ℝ → ℝ)
    (h : Assumptions.EqdCurvatureMass μX p q w) :
    Assumptions.EqdAlphaNonzero μX p q w := by
  apply lt_of_lt_of_le h
  apply measure_mono
  intro z hz
  exact (mul_ne_zero_iff.mp hz).1

lemma strict_norm_budget {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (C : ℝ)
    (h : eLpNorm f ⊤ μ < ENNReal.ofReal C) :
    0 < C ∧ ∀ᵐ o ∂μ, |f o| ≤ C := by
  have hC : 0 < C := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h)
  exact ⟨hC, Case1FeasibilityComponents.ae_abs_of_top_bound μ f C hC.le h.le⟩

/-- The revised EQD floor bound, with precisely the printed density smoothness and curvature condition. -/
theorem EqdRadiusFloor
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ cmin : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hfloor : 0 < cmin) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (Assumptions.ExampleRadiusRegime cmin) := by
  have hX := strict_norm_budget _ _ _ hslack.1
  have hY := strict_norm_budget _ _ _ hslack.2.1
  have hYY := strict_norm_budget _ _ _ hslack.2.2
  have hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂ := by
    refine ⟨hX.1, hY.1, hYY.1, ?_⟩
    filter_upwards [hX.2, hY.2, hYY.2] with o hx hy hyy
    exact ⟨hx,hy,hyy⟩
  have hweight : Assumptions.EqdWeightSmoothBounded w (max 0 W) (max 1 CW) := by
    refine ⟨le_max_left _ _, (by have := le_max_left (1 : ℝ) CW; linarith), fun x => ⟨(hw x).1, ?_⟩⟩
    intro t ht
    exact ⟨((hw x).2 t ht).1.trans (le_max_right _ _),
      ((hw x).2 t ht).2.trans (le_max_right _ _)⟩
  have hAlpha := eqd_alpha_nonzero_of_curvature μX phat q w hcurvature
  have hr : 0 < l/4 := div_pos hb.1 (by norm_num)
  have hRate := RevisedEqd.EqdJointFamilyBridge.original_joint_smooth_lower_rate
    μX Phat phat l u CX CY₁ CY₂ (max 0 W) (max 1 CW) q (l/4) w hr hq hp hc hb hd
    hmixed hweight hwmeas hboundary hAlpha hcurvature ⟨inferInstance,hnondeg⟩
    ξ cmin hξ hfloor
  have hSub := application_subset_bounded
    ((μX.prod intervalReference).prod intervalReference)
    (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂)
    (RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂) (l/4) (l/2) (2*u)
  rw [← EqdJointFamilyBridge.joint_application_laws_eq_source μX l u CX CY₁ CY₂
    (l/4) hb.1 (RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂)] at hSub
  exact single_rate_of_cs_rate _ _ _ _ _ hSub Phat ξ
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true _ hRate

/-- The revised EQD floor-free bound, with precisely the printed density smoothness and curvature condition. -/
theorem EqdAllRadii
    (K : ℕ) (_hK : 2 ≤ K) (S : Set (Fin (K-1) → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (_hUniform : MeasureTheory.pdf.IsUniform (fun x : S => x.val) S μX volume)
    (Phat : ProbabilityMeasure ((S × ℝ) × ℝ)) (phat : (S × ℝ) × ℝ → ℝ)
    (hp : RepresentsDensity ((μX.prod intervalReference).prod intervalReference) Phat phat)
    (w : S × ℝ → ℝ) (W CW l u CX CY₁ CY₂ q ξ : ℝ)
    (hq : 0 < q ∧ q < 1)
    (hw : ∀ x, ContDiffOn ℝ 1 (fun t => w (x,t)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |w (x,t)| ≤ W ∧
        |derivWithin (fun s => w (x,s)) (Set.Icc 0 1) t| ≤ CW)
    (hwmeas : Assumptions.EqdWeightJointMeasurable w)
    (hboundary : Assumptions.EqdWeightBoundary w)
    (hc : RevisedEqd.Assumptions.EqdDensityDifferentiability phat)
    (hb : Assumptions.EqdDensityBounds μX phat l u)
    (hmixed : Assumptions.EqdDensityMixedDerivatives phat)
    (hslack : eLpNorm (fun o => derivWithin (fun t => phat ((o.1.1,t),o.2))
      (Set.Icc 0 1) o.1.2) ⊤ ((μX.prod intervalReference).prod intervalReference) <
        ENNReal.ofReal CX ∧
      eLpNorm (fun o => derivWithin (fun y => phat (o.1,y)) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₁ ∧
      eLpNorm (fun o => derivWithin (fun y => derivWithin (fun v => phat (o.1,v))
        (Set.Icc 0 1) y) (Set.Icc 0 1) o.2)
        ⊤ ((μX.prod intervalReference).prod intervalReference) < ENNReal.ofReal CY₂)
    (hnondeg : Nonempty (Definitions.Nondegenerate μX 10))
    (hcurvature : Assumptions.EqdCurvatureMass μX phat q w)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX,
      EqdFloorFree.conditionalQuantileDerivative phat q w x = a) :
    let pa := RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂
    let p := anchoredApplicationDensity ((μX.prod intervalReference).prod intervalReference)
      (EqdSmoothDomain l u CX CY₁ CY₂) Phat pa
    let qdens := applicationDensity (μX.prod intervalReference) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma (fun x h => eqdGammaSlice x h q) (p P)
    let α := fun P Q => Definitions.selectedAlpha (eqdAlphaSlice q w) (p P) (qdens Q)
    let χ := fun P (_Q : ProbabilityMeasure (S × ℝ)) => Definitions.EqdTarget μX P q w
    singleSampleLowerRate χ γ α
      (boundedDensityLaws ((μX.prod intervalReference).prod intervalReference)
        (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂) (l/2) (2*u))
      Phat ξ true (fun eg ea => Assumptions.TolerancesVanish
        (fun N => (eg N : ℝ)) (fun N => (ea N : ℝ))) := by
  have hX := strict_norm_budget _ _ _ hslack.1
  have hY := strict_norm_budget _ _ _ hslack.2.1
  have hYY := strict_norm_budget _ _ _ hslack.2.2
  have hd : Assumptions.EqdDensityDerivativeBudgets μX phat CX CY₁ CY₂ := by
    refine ⟨hX.1, hY.1, hYY.1, ?_⟩
    filter_upwards [hX.2, hY.2, hYY.2] with o hx hy hyy
    exact ⟨hx,hy,hyy⟩
  have hweight : Assumptions.EqdWeightSmoothBounded w (max 0 W) (max 1 CW) := by
    refine ⟨le_max_left _ _, (by have := le_max_left (1 : ℝ) CW; linarith), fun x => ⟨(hw x).1, ?_⟩⟩
    intro t ht
    exact ⟨((hw x).2 t ht).1.trans (le_max_right _ _),
      ((hw x).2 t ht).2.trans (le_max_right _ _)⟩
  have hAlpha := eqd_alpha_nonzero_of_curvature μX phat q w hcurvature
  have hr : 0 < l/4 := div_pos hb.1 (by norm_num)
  have hRate := RevisedEqd.EqdJointAllRadii.joint_lower_rate_all_radii
    μX Phat phat l u CX CY₁ CY₂ (max 0 W) (max 1 CW) q (l/4) w hr hq hp hc hb hd
    hmixed hweight hwmeas hboundary hAlpha hcurvature ⟨inferInstance,hnondeg⟩
    ξ hξ hNonconst
  have hSub := application_subset_bounded
    ((μX.prod intervalReference).prod intervalReference)
    (EqdJointFamilyBridge.sourceJointDensityDomain μX l u CX CY₁ CY₂)
    (RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂) (l/4) (l/2) (2*u)
  rw [← EqdJointFamilyBridge.joint_application_laws_eq_source μX l u CX CY₁ CY₂
    (l/4) hb.1 (RevisedEqd.eqdAnchorDensity μX Phat l u CX CY₁ CY₂)] at hSub
  exact single_rate_of_cs_rate _ _ _ _ _ hSub Phat ξ
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true _ hRate

end Papers.GeneralFunctional.RevisedExamples

#print axioms Papers.GeneralFunctional.RevisedExamples.EqdRadiusFloor
#print axioms Papers.GeneralFunctional.RevisedExamples.EqdAllRadii
