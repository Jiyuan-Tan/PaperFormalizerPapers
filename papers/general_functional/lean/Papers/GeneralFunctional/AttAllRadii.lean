module

public import Papers.GeneralFunctional.AttFloorFree
public import Papers.GeneralFunctional.FloorFreeTransport
public import Papers.GeneralFunctional.AlignmentV2NaturalOverviewComponents

/-!
# Treated-population example: the lower rate without the floor on the radii

The rate on the lifted model, its transfer to the original model, and the statement under the
hypotheses of the example theorem.
Source: `sections/main/examples.tex`, treated-population example, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AttFloorFree
open Papers.GeneralFunctional.LateF4CausalRepair
open Papers.GeneralFunctional.AttRateTransportComponents

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1600000 in
-- the proof unpacks the application framework and calls the root-`n` theorem
/-- Under [the anchor conditions of the treated-population
example](hyp:hp,hc,hOverlap,hBounds,hNondeg,hr,hξ), if [the product of the anchor's propensity
score and control regression is not almost everywhere an affine function of the propensity
score](hyp:hNonconst), [the lower rate on the lifted model holds for all vanishing radius
sequences](goal). -/
lemma concrete_att_lifted_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => phat (o.1.1,(o.1.2,o.2))) false x =
      c₀ + c₁ * binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x) :
    let ell := l*c^2
    let Phat : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) := liftAbsentLaw P
    let Qhat : ProbabilityMeasure (X × PUnit.{1}) := liftAbsentTarget (attTargetLaw P)
    let p : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) →
        (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
      absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
    let q := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
    let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
    let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
    let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    ConcreteLowerRateAllRadii χ γ α model Phat Qhat ξ ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
      false := by
  classical
  dsimp only
  let ell := l*c^2
  let M : Set (PUnit.{1} × (Bool × Bool) → ℝ) := {h | ∀ o,ell/2 ≤ h o ∧ h o ≤ 2*u}
  let μ := (μX.prod (Measure.count : Measure PUnit.{1})).prod
    (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{1})
  let Phat : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) := liftAbsentLaw P
  let Qhat : ProbabilityMeasure (X × PUnit.{1}) := liftAbsentTarget (attTargetLaw P)
  let p : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) →
      (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let q := applicationDensity ν (fun _ => True)
  let model := absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)) attTargetLaw
  let coupling := fun R S => (R,S) ∈ model
  let γ := fun R => Definitions.selectedGamma attGammaSlice (p R)
  let α := fun R S => Definitions.selectedAlpha attAlphaSlice (p R) (q S)
  let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hFloorRate : ConcreteLowerRate χ γ α model Phat Qhat ξ 1
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false :=
    AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_lifted_lower_rate μX P phat
      hp c l u r hc hOverlap hBounds hNondeg hr ξ 1 hξ one_pos
  have hFrame : ApplicationFramework μX (Measure.count : Measure PUnit.{1})
      (Measure.count : Measure (Bool × Bool)) M model Phat Qhat p q attGammaSlice attAlphaSlice
      (fun z h => h z) (fun o a => (if o.2.1 then 0 else 1)*((if o.2.2 then 1 else 0)-a)) χ false :=
    AttSuppliedDensityComponents.AttApplicationComponents.concrete_att_application_framework μX P
      phat hp c l u r hc hOverlap hBounds hNondeg hr 0
  have hAdAll : ∀ PQ ∈ model,Assumptions.AdmissiblePresentation μX
      (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool)) M model
      PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2) (2*u)
      (half_pos hell) PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure PUnit.{1})
      (Measure.count : Measure (Bool × Bool)) M p q coupling = model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX
      (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool)) M model p q
      hAdAll
  obtain ⟨_normG,_normK,_domain,_Φ,_rReg,_ct,_L1,_L2,_Lchi2,_Lchi3,_d0,_d1,_e0,_e1,_dc,
    _hNG,_hNK,_hModG,_hModK,hAnchor,hConv,hOwner,_⟩ := hFrame
  have hSelf : p Phat = (fun o => phat (o.1.1,o.2)) :=
    AttUniformNuisanceComponents.absent_anchor_value μX
      (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  have hPoint := AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc
    hOverlap hBounds
  let b₁ := max (2*u) ((2*u)/(ell/2))
  have hb₁ : ell/2 ≤ b₁ := by
    obtain ⟨o⟩ := P.nonempty
    have hL : ell/2 ≤ 2*u := by linarith [(hPoint o).1,(hPoint o).2,hBounds.2.1]
    exact hL.trans (le_max_left _ _)
  have hDensity : Assumptions.DensityBounded μ ν Phat Qhat (p Phat) (q Qhat) := by
    refine ⟨ell/2,b₁,hAnchor.2.1,hAnchor.2.2.1,half_pos hell,hb₁,?_,?_⟩
    · rw [hSelf]
      exact ae_of_all _ fun o => ⟨by linarith [(hPoint (o.1.1,o.2)).1],
        (hPoint (o.1.1,o.2)).2.trans ((by linarith [hBounds.2.1] : u ≤ 2*u).trans
          (le_max_left _ _))⟩
    · have hB := AttScoreComponents.full_model_target_bounds μX phat r (ell/2) (2*u)
        (half_pos hell) Phat Qhat hAnchor.1
      filter_upwards [hB] with z hz
      change 2*(ell/2) ≤ q Qhat z ∧ q Qhat z ≤ (2*u)/(ell/2) at hz
      exact ⟨by linarith [hz.1],hz.2.trans (le_max_right _ _)⟩
  have hDir := att_reweighting_direction μX P phat hp c l u r hc hOverlap hBounds hr hNonconst
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := (Measure.count : Measure PUnit.{1}))
    (μW := (Measure.count : Measure (Bool × Bool)))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (valueγ := attGammaSlice) (valueα := attAlphaSlice) (ξ := ξ) (χ := χ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ)
    (h_normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν)
    (h_convex := hConv) (h_density := hDensity)
    (h_parametric := by simpa only [hModelEq] using hDir)
    (h_quantile := hξ)
    (h_meas := by
      intro R S hRS
      rw [hModelEq] at hRS
      exact hOwner.selected_measurable R S (hAdAll (R,S) hRS))
  simp only [hModelEq] at hRoot
  exact ConcreteFloorFree.all_radii_of_floor_and_root χ γ α model Phat Qhat ξ 1
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ one_pos hFloorRate hRoot

set_option maxHeartbeats 1600000 in
-- the proof transfers the lifted rate through the experiment that drops the unused coordinate
/-- Under [the anchor conditions of the treated-population
example](hyp:hp,hc,hOverlap,hBounds,hNondeg,hr,hξ), if [the product of the anchor's propensity
score and control regression is not almost everywhere an affine function of the propensity
score](hyp:hNonconst), [the lower rate for the control-mean target on the original model holds
for all vanishing radius sequences](goal). -/
lemma concrete_att_flat_control_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hNondeg : Assumptions.AttSlicingNondegeneracy μX) (hr : 0 < r)
    (ξ : ℝ) (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => phat (o.1.1,(o.1.2,o.2))) false x =
      c₀ + c₁ * binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x) :
    let p := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) P phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
      (fun _ => True) phat r (l*c^2/2) (2*u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun R x => p R (x,(false,true))/(p R (x,(false,false))+p R (x,(false,true)))
    let α := fun R Q x => q Q x/(p R (x,(false,false))+p R (x,(false,true)))
    let χ := fun R (Q : ProbabilityMeasure X) => ∫ x,γ R x ∂(Q : Measure X)
    ConcreteLowerRateAllRadii χ γ α model P (attTargetLaw P) ξ
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ false := by
  classical
  dsimp only
  let ell := l*c^2
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (ell/2) (2*u)
  let pF := anchoredApplicationDensity (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) P phat
  let qF := applicationDensity μX (fun _ => True)
  let pL : ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) →
      (X × PUnit.{1}) × (Bool × Bool) → ℝ :=
    absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
  let qL := applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True)
  let gF := fun R x => pF R (x,(false,true))/(pF R (x,(false,false))+pF R (x,(false,true)))
  let aF := fun R Q x => qF Q x/(pF R (x,(false,false))+pF R (x,(false,true)))
  let gL := fun R => Definitions.selectedGamma attGammaSlice (pL R)
  let aL := fun R Q => Definitions.selectedAlpha attAlphaSlice (pL R) (qL Q)
  let χF := fun R (Q : ProbabilityMeasure X) => ∫ x,gF R x ∂(Q : Measure X)
  let χL := Definitions.CsTargetFunctional (fun z h => h z) gL
  let mF := coupledApplicationClass laws attTargetLaw
  let mL : Set (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) ×
      ProbabilityMeasure (X × PUnit.{1})) := absentModel laws attTargetLaw
  have hξPos : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hPoint : ∀ o, ell ≤ phat o ∧ phat o ≤ u :=
    AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hPmem : P ∈ laws :=
    ⟨phat,hp,trivial,
      AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound _ _ _ r
        (ae_of_all _ fun o => by
          rw [sub_self,abs_zero]
          exact hr.le),
      ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).1,(hPoint o).2,hell]⟩⟩
  have hLiftRate : ConcreteLowerRateAllRadii χL gL aL mL (liftAbsentLaw P)
      (liftAbsentTarget (attTargetLaw P)) ξ hξPos false :=
    concrete_att_lifted_all_radii μX P phat hp c l u r hc hOverlap hBounds hNondeg hr ξ hξ
      hNonconst
  refine all_radii_of_risk_le χF gF aF mF P (attTargetLaw P) χL gL aL mL (liftAbsentLaw P)
    (liftAbsentTarget (attTargetLaw P)) ξ hξPos false ?_ hLiftRate
  intro eg ea n hN
  let fClass := fittedUncertaintyClass mF gF aF (gF P) (aF P (attTargetLaw P)) eg ea
  let lClass := fittedUncertaintyClass mL gL aL (gL (liftAbsentLaw P))
    (aL (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))) eg ea
  let Φ : (ProbabilityMeasure (X × (Bool × Bool)) × ProbabilityMeasure X) →
      (ProbabilityMeasure ((X × PUnit.{1}) × (Bool × Bool)) ×
        ProbabilityMeasure (X × PUnit.{1})) :=
    fun RS => (liftAbsentLaw RS.1,liftAbsentTarget RS.2)
  let drop := sampleMap (fun o : (X × PUnit.{1}) × (Bool × Bool) => (o.1.1,o.2)) Prod.fst n
  have hDrop : Measurable drop := sample_map_measurable _ _
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) measurable_fst n
  have hCover : ∀ PQ ∈ lClass,∃ RS ∈ fClass,Φ RS = PQ :=
    att_fitted_class_lift_cover μX P phat hp r (ell/2) (2*u) (half_pos hell) hPmem eg ea
  have hExperiment : ∀ RS ∈ fClass,
      (jointSampleLaw (Φ RS).1 (Φ RS).2 n).map drop = jointSampleLaw RS.1 RS.2 n := by
    intro RS _hRS
    exact singleton_joint_sample_drop RS.1 RS.2 n
  have hTarget : ∀ RS ∈ fClass,χL (Φ RS).1 (Φ RS).2 = χF RS.1 RS.2 := by
    intro RS _hRS
    exact control_target_lift μX P phat hp.1 RS.1 RS.2
  exact cs_minimax_le_of_experiment_map χF χL n hN ξ hξPos fClass lClass Φ drop hDrop hCover
    hExperiment hTarget

set_option maxHeartbeats 1600000 in
-- the proof passes to a bounded version of the anchor density and back
/-- Under the hypotheses of the treated-population example theorem other than the floor constant
([representation](hyp:hp), [the overlap margin](hyp:hc), [bounded conditional
versions](hyp:hoverlap), [the treated-covariate density and marginal bounds](hyp:_hqWitness,hb),
[slicing](hyp:hnondeg), [the confidence level](hyp:hξ) and [a positive locality
radius](hyp:hr)), if [the product of the anchor's propensity score and control regression is not
almost everywhere an affine function of the propensity score](hyp:hNonconst), [the lower rate for
the control-mean target holds for all vanishing radius sequences](goal). -/
theorem AttAllRadii (K : ℕ) (S : Set (Fin K → ℝ))
    (μX : Measure S) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure (S × (Bool × Bool))) (phat : S × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) Phat phat)
    (c l u ξ : ℝ) (hc : Assumptions.AttConstant c)
    (hoverlap : AttActualConditionalVersions Phat c)
    (qWitness : S → ℝ)
    (_hqWitness : RepresentsDensity μX (attTargetLaw Phat) qWitness)
    (hb : Assumptions.AttAnchorMarginalBounds
      (fun o => phat (o.1.1, (o.1.2, o.2)))
      qWitness l u)
    (hnondeg : CompactUniformReferenceComponents.SourceAttSlicingNondegeneracy S μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (r : ℝ) (hr : 0 < r)
    (hNonconst : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => phat (o.1.1,(o.1.2,o.2))) false x =
      c₀ + c₁ * binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x) :
    let μ := μX.prod (Measure.count : Measure (Bool × Bool))
    let p := anchoredApplicationDensity μ (fun _ => True) Phat phat
    let q := applicationDensity μX (fun _ => True)
    let laws := applicationLawClass μ (fun _ => True) phat r (l * c ^ 2 / 2) (2 * u)
    let model := coupledApplicationClass laws attTargetLaw
    let γ := fun P x => p P (x, (false, true)) / (p P (x, (false, false)) + p P (x, (false, true)))
    let α := fun P Q x => q Q x / (p P (x, (false, false)) + p P (x, (false, true)))
    let χ := fun P (Q : ProbabilityMeasure S) => ∫ x, γ P x ∂(Q : Measure S)
    ConcreteLowerRateAllRadii χ γ α model Phat (attTargetLaw Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1, hξ.2⟩ false := by
  have hξ' : 0 < ξ ∧ ξ < 1 := ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩
  have hMass : ∀ᵐ x ∂μX, 0 < attMass phat x := ae_of_all _ fun x => by
    have h := hb.1.trans_le (hb.2.2 x).1
    simpa only [attMass,binaryCovariateMass,binaryTreatmentMass,add_assoc] using h
  have hAE := (att_overlap_iff_actual_conditional_versions μX Phat phat hp hMass c hc).mpr hoverlap
  obtain ⟨pNice,hpNice,hEq,_hMassEq,hOverlap,hBounds,hClasses⟩ :=
    att_bounded_anchor_version μX Phat phat hp qWitness c l u hc hb hAE
  have hcells : ∀ᵐ x ∂μX, ∀ dy : Bool × Bool, pNice (x,dy) = phat (x,dy) :=
    (Measure.ae_ae_of_ae_prod hEq).mono fun x hx => Measure.ae_count_iff.mp hx
  have hNonNice : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μX,
      binaryPropensity (fun o => pNice (o.1.1,(o.1.2,o.2))) x *
        binaryArmMean (fun o => pNice (o.1.1,(o.1.2,o.2))) false x =
      c₀ + c₁ * binaryPropensity (fun o => pNice (o.1.1,(o.1.2,o.2))) x := by
    rintro ⟨c₀,c₁,h⟩
    apply hNonconst
    refine ⟨c₀,c₁,?_⟩
    filter_upwards [h,hcells] with x hx hc'
    have e1 : binaryPropensity (fun o => pNice (o.1.1,(o.1.2,o.2))) x =
        binaryPropensity (fun o => phat (o.1.1,(o.1.2,o.2))) x := by
      change (pNice (x,(true,false)) + pNice (x,(true,true))) /
          ((pNice (x,(false,false)) + pNice (x,(false,true))) +
            (pNice (x,(true,false)) + pNice (x,(true,true)))) =
        (phat (x,(true,false)) + phat (x,(true,true))) /
          ((phat (x,(false,false)) + phat (x,(false,true))) +
            (phat (x,(true,false)) + phat (x,(true,true))))
      rw [hc' (true,false),hc' (true,true),hc' (false,false),hc' (false,true)]
    have e2 : binaryArmMean (fun o => pNice (o.1.1,(o.1.2,o.2))) false x =
        binaryArmMean (fun o => phat (o.1.1,(o.1.2,o.2))) false x := by
      change pNice (x,(false,true)) / (pNice (x,(false,false)) + pNice (x,(false,true))) =
        phat (x,(false,true)) / (phat (x,(false,false)) + phat (x,(false,true)))
      rw [hc' (false,false),hc' (false,true)]
    rw [← e1,← e2]
    exact hx
  have hFlat := concrete_att_flat_control_all_radii μX Phat pNice hpNice c l u r hc hOverlap
    hBounds (CompactUniformReferenceComponents.att_source_to_generic S μX hnondeg) hr ξ hξ
    hNonNice
  dsimp only at hFlat ⊢
  rw [hClasses r (l*c^2/2) (2*u)] at hFlat
  have hlo : 0 < l*c^2/2 := div_pos (mul_pos hb.1 (sq_pos_of_pos hc.1)) (by norm_num)
  have hLaws := att_application_positive μX phat r (l*c^2/2) (2*u) hlo
  let laws := applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
    (fun _ => True) phat r (l*c^2/2) (2*u)
  have hStep1 : ConcreteLowerRateAllRadii (attSelectedControlTarget μX Phat phat)
      (attSelectedGamma μX Phat pNice) (attSelectedAlpha μX Phat pNice)
      (coupledApplicationClass laws attTargetLaw) Phat (attTargetLaw Phat) ξ hξ' false :=
    FloorFreeTransport.all_radii_congr_on_model (coupledApplicationClass laws attTargetLaw)
      (attSelectedGamma μX Phat pNice) (attSelectedAlpha μX Phat pNice) Phat (attTargetLaw Phat)
      ξ hξ' false (attSelectedControlTarget μX Phat phat) (attSelectedControlTarget μX Phat pNice)
      (fun RS hRS => ((att_selected_targets_congr μX Phat pNice phat hEq laws hLaws RS hRS).1).symm)
      hFlat
  exact FloorFreeTransport.all_radii_congr_fitted (coupledApplicationClass laws attTargetLaw)
    (attSelectedControlTarget μX Phat phat)
    (attSelectedGamma μX Phat phat) (attSelectedGamma μX Phat pNice)
    (attSelectedAlpha μX Phat phat) (attSelectedAlpha μX Phat pNice)
    Phat (attTargetLaw Phat) ξ hξ' false
    (fun eg ea => (att_selected_fitted_class_congr μX Phat (attTargetLaw Phat) pNice phat
      hpNice.1 hp.1 hEq laws hLaws eg ea).symm)
    hStep1

end Papers.GeneralFunctional.AttFloorFree
