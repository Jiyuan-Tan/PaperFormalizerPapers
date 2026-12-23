module

public import Papers.GeneralFunctional.BinaryReweighting
public import Papers.GeneralFunctional.Helpers.Case2QuadraticOnlyStrict
public import Papers.GeneralFunctional.T14

/-!
# The log-odds example without the lower floor on the radii

If the anchor's log-odds contrast `γ(1,x) - γ(0,x)` is not almost everywhere constant, the lower
rate of the log-odds example, with the squared regression radius, holds for all vanishing radius
sequences.
Source: `sections/main/examples.tex`, Theorem `thm:lod`, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.LodFloorFree
open AEParametricRatePreserving

variable {X : Type*} [MeasurableSpace X]

/-- For [a raw density of covariates, binary treatment and binary response](hyp:p) and
[a covariate](hyp:x), [the log-odds contrast is the log odds of the treated arm mean minus the
log odds of the control arm mean](goal). -/
noncomputable def lodContrast (p : (X × Bool) × Bool → ℝ) (x : X) : ℝ :=
  logOdds (binaryArmMean p true x) - logOdds (binaryArmMean p false x)

/-- [The log-odds contrast of a measurable density is measurable](goal), for
[a measurable density](hyp:hp). -/
lemma lodContrast_measurable (p : (X × Bool) × Bool → ℝ) (hp : Measurable p) :
    Measurable (lodContrast p) := by
  have hcell : ∀ d y, Measurable fun x : X => p ((x,d),y) := fun d y =>
    hp.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hmean : ∀ d, Measurable fun x : X => binaryArmMean p d x := fun d =>
    (hcell d true).div ((hcell d false).add (hcell d true))
  have hlo : ∀ d, Measurable fun x : X => logOdds (binaryArmMean p d x) := fun d =>
    Real.measurable_log.comp ((hmean d).div (measurable_const.sub (hmean d)))
  exact (hlo true).sub (hlo false)

/-- For [two reals between positive bounds](hyp:hl,ha,hb), [the log odds of the first divided by
their sum is at most the logarithm of the ratio of the bounds in absolute value](goal). -/
lemma abs_logOdds_ratio_le (l u a b : ℝ) (hl : 0 < l)
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) :
    |logOdds (a / (b + a))| ≤ Real.log (u / l) := by
  have ha0 : 0 < a := hl.trans_le ha.1
  have hb0 : 0 < b := hl.trans_le hb.1
  have hu : 0 < u := ha0.trans_le ha.2
  have hsum : b + a ≠ 0 := (add_pos hb0 ha0).ne'
  have hEq : a / (b + a) / (1 - a / (b + a)) = a / b := by
    have h1 : 1 - a / (b + a) = b / (b + a) := by
      rw [eq_div_iff hsum,sub_mul,div_mul_cancel₀ _ hsum]
      ring
    rw [h1,div_div_div_cancel_right₀ hsum]
  unfold logOdds
  rw [hEq]
  have h1 : l / u ≤ a / b := div_le_div₀ ha0.le ha.1 hb0 hb.2
  have h2 : a / b ≤ u / l := div_le_div₀ hu.le ha.2 hl hb.1
  have hlow : Real.log (l / u) ≤ Real.log (a / b) := Real.log_le_log (div_pos hl hu) h1
  have hup : Real.log (a / b) ≤ Real.log (u / l) := Real.log_le_log (div_pos ha0 hb0) h2
  have hinv : Real.log (l / u) = -Real.log (u / l) := by
    rw [← Real.log_inv,inv_div]
  rw [hinv] at hlow
  exact abs_le.mpr ⟨hlow,hup⟩

set_option maxHeartbeats 1600000 in
/-- Under [the log-odds anchor conditions](hyp:hb,hr,hNonzero,hNontrivial,hξ), if [the anchor's
log-odds contrast is not almost everywhere constant](hyp:hNonconst), [the log-odds lower rate,
with the squared regression radius, holds for all vanishing radius sequences](goal), with no
lower floor on the radii. -/
theorem concrete_integral_lower_rate_all_radii
    (μX : Measure X) [IsProbabilityMeasure μX]
    (Phat : ProbabilityMeasure ((X × Bool) × Bool)) (phat : (X × Bool) × Bool → ℝ)
    (l u r ξ : ℝ) (hb : Assumptions.LodAnchorDensity μX Phat phat l u) (hr : 0 < r)
    (hNonzero : Assumptions.LodNondegeneracy Phat phat)
    (hNontrivial : Assumptions.CondSpaceNontrivial μX)
    (hξ : Assumptions.ExamplesQuantileLevel ξ)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂μX, lodContrast phat x = a) :
    let p := binaryPresentation μX Phat phat
    let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
    let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
    let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
    let χ := Definitions.CsTargetFunctional armContrastMap γ
    let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
    ConcreteLowerRateAllRadii χ γ α model Phat (trainingMarginal Phat) ξ
      ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ true := by
  classical
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χ := Definitions.CsTargetFunctional armContrastMap γ
  let M := binarySliceClass l u
  let Qhat := trainingMarginal Phat
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  let coupling := fun P Q => (P,Q) ∈ model
  let μ := (μX.prod (Measure.count : Measure Bool)).prod (Measure.count : Measure Bool)
  let ν := μX.prod (Measure.count : Measure Bool)
  let νρ := fun R => conditionalScoreDerivative (Measure.count : Measure Bool) (p R) lodScore (γ R)
  let νm := fun R S z => -α R S z*νρ R z
  let γC := fun R => selectedFunctionClass ν (γ R)
  let αC := fun R S => selectedFunctionClass ν (α R S)
  let Γγ := fun (x : X) h => selectedFunctionClass (Measure.count : Measure Bool) (lodGammaSlice x h)
  let Γα := fun (x : X) h k => selectedFunctionClass (Measure.count : Measure Bool) (binaryAlphaSlice x h k)
  have hFloorRate := LodApplicationComponents.concrete_integral_lower_rate μX Phat phat l u r ξ 1
    hb hr hNonzero hNontrivial hξ one_pos
  have hFrame : ApplicationFramework μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q lodGammaSlice binaryAlphaSlice armContrastMap lodScore χ true :=
    LodApplicationComponents.integral_framework μX Phat phat l u r hb hr hNonzero 0
  have hAll : ∀ PQ ∈ model, Assumptions.AdmissiblePresentation μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model PQ.1 PQ.2 (p PQ.1) (q PQ.2) := by
    intro PQ hPQ
    exact AteApplicationComponents.binary_candidate_admissible μX Phat phat hb.1 r l u PQ.1 PQ.2 hPQ
  have hModelEq : feasibleModel μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M p q coupling=model :=
    AteConcreteApplicationComponents.selected_feasible_model_eq μX (Measure.count : Measure Bool) (Measure.count : Measure Bool) M model p q hAll
  obtain ⟨normG,normK,domain,Φ,rReg,ct,L₁,L₂,Lχ₂,Lχ₃,d₀,d₁,e₀,e₁,dc,
    hG,hK,hModG,hModK,hAnchor,hConv,hOwner,hSlice,hRiesz,hInt,hRep,_hChiEq,hDom,_hFloorFrame,hNeigh,
    hC2,hBounds,hTaylor,hChange,hTargetC2,hHessian,hAt,hInv,hTwo,hCurv,hParam,hMod,hPure,_hScore⟩ := hFrame
  have hDirections : Assumptions.MainDirectionsWith μX (Measure.count : Measure Bool) (Measure.count : Measure Bool)
      M model Phat Qhat p q (p Phat) (q Qhat) normG normK χ lodGammaSlice binaryAlphaSlice true true :=
    ⟨d₀,d₁,e₀,e₁,dc,ct,hAt,hInv,hTwo,hCurv,hParam,(fun _ => hMod),hPure⟩
  have hDensity := LodApplicationComponents.anchor_density_bounded μX Phat phat l u hb
  have hQuad := Case2QuadraticOnlyStrict.MainQuadraticOnly
    (μ₁ := μX) (μ₂ := (Measure.count : Measure Bool)) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := normG) (normK := normK) (m₁ := armContrastMap) (ρ := lodScore)
    (νm := νm) (νρ := νρ) (domain := domain) (γClass := γC) (αClass := αC)
    (Γγ := Γγ) (Γα := Γα) (valueγ := lodGammaSlice) (valueα := binaryAlphaSlice)
    (Φ := Φ) (r := rReg) (ct := ct) (L₁ := L₁) (L₂ := L₂) (Lχ₂ := Lχ₂) (Lχ₃ := Lχ₃)
    (ξ := ξ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := hG) (h_normK := hK) (h_normModG := hModG) (h_normModK := hModK)
    (h_density := hDensity) (h_nontrivial := hNontrivial) (h_convex := hConv)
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
    (h_targetC2 := by simpa only [hModelEq] using hTargetC2)
    (h_hessian := by simpa only [hModelEq] using hHessian)
    (h_directions := by simpa only [hModelEq] using hDirections)
    (h_owner := by simpa only [hModelEq] using hOwner)
    (h_quantile := hξ)
  simp only [hModelEq] at hQuad
  have hAnchorMem : (Phat,Qhat) ∈ model := hAnchor.1
  have hModelRep : ∀ P Q, (P,Q) ∈ model →
      RepresentsDensity μ P (p P) ∧ RepresentsDensity ν Q (q Q) := by
    intro P Q hPQ
    have hAd := AteApplicationComponents.binary_candidate_admissible μX Phat phat hb.1 r l u P Q hPQ
    exact ⟨hAd.2.1,hAd.2.2.1⟩
  have hDir := BinaryReweighting.binary_reweighting_direction_of_cells μX Phat phat hb.1 l u r
    hb.2.1 (hb.2.1.trans_le hb.2.2.1) hr hb.2.2.2 hAnchorMem lodGammaSlice χ
    (lodContrast phat) (2 * Real.log (u / l)) (lodContrast_measurable phat hb.1.1)
    (by
      intro x
      have h1 := abs_logOdds_ratio_le l u (phat ((x,true),true)) (phat ((x,true),false)) hb.2.1
        (hb.2.2.2 _) (hb.2.2.2 _)
      have h0 := abs_logOdds_ratio_le l u (phat ((x,false),true)) (phat ((x,false),false)) hb.2.1
        (hb.2.2.2 _) (hb.2.2.2 _)
      change |logOdds (phat ((x,true),true) / (phat ((x,true),false) + phat ((x,true),true))) -
        logOdds (phat ((x,false),true) / (phat ((x,false),false) + phat ((x,false),true)))| ≤ _
      exact (abs_sub _ _).trans (by linarith))
    hNonconst
    (by
      intro s hs pP hpP
      have h := (AteFloorFree.binary_scale_invariance μX phat pP (fun _ => 0) (fun _ => 0) s hs hpP).1
      filter_upwards [h] with z hz
      change logOdds (Definitions.selectedGamma binaryGammaSlice pP z) =
        logOdds (Definitions.selectedGamma binaryGammaSlice phat z)
      rw [hz])
    (by
      intro P Q hPQ hγ
      have hQac : (Q : Measure (X × Bool)) ≪ ν := by
        rw [← (hModelRep P Q hPQ).2.2.2]
        exact withDensity_absolutelyContinuous _ _
      exact BinaryReweighting.contrast_integral_of_ae μX
        (Definitions.selectedGamma lodGammaSlice phat) _ Q hQac hγ)
  have hRoot := ParametricRatePreservingStrict.parametric_rootn_preserving_strict_forχ
    (μ₁ := μX) (μ₂ := (Measure.count : Measure Bool)) (μW := (Measure.count : Measure Bool))
    (M := M) (p := p) (q := q) (coupling := coupling) (Phat := Phat) (Qhat := Qhat)
    (normG := ReferenceDirectionNormComponents.referenceDensityGauge μ)
    (normK := ReferenceDirectionNormComponents.referenceDensityGauge ν)
    (valueγ := lodGammaSlice) (valueα := binaryAlphaSlice) (ξ := ξ) (χ := χ)
    (h_anchor := by simpa only [hModelEq] using hAnchor)
    (h_normG := ReferenceDirectionNormComponents.gauge_isDirectionNorm μ)
    (h_normK := ReferenceDirectionNormComponents.gauge_isDirectionNorm ν)
    (h_convex := hConv) (h_density := hDensity)
    (h_parametric := by simpa only [hModelEq] using hDir)
    (h_quantile := hξ)
    (h_meas := by
      intro P Q hPQ
      rw [hModelEq] at hPQ
      exact hOwner.selected_measurable P Q (hAll (P,Q) hPQ))
  simp only [hModelEq] at hRoot
  exact ConcreteFloorFree.all_radii_of_floor_root_and_quadratic χ γ α model Phat Qhat ξ 1
    ⟨lt_trans (by norm_num) hξ.1,hξ.2⟩ one_pos hFloorRate hRoot hQuad

set_option maxHeartbeats 1600000 in
/-- Under the conditions of the log-odds example theorem other than the floor constant, if
[the anchor's log-odds contrast is not almost everywhere constant](hyp:hNonconst), [the expected
absolute error of every measurable estimator of the log-odds target is eventually at least a
constant times the squared regression radius plus the product of the radii plus the inverse
square root of the sample size, for all vanishing radius sequences](goal). -/
theorem LodAllRadii (K : ℕ) (hK : 1 ≤ K)
    (Phat : ProbabilityMeasure ((AteCube K × Bool) × Bool))
    (phat : (AteCube K × Bool) × Bool → ℝ)
    (l u η : ℝ)
    (hb : Assumptions.LodAnchorDensity (ateCubeReference K) Phat phat l u)
    (_hoverlap : Assumptions.LodOverlap Phat phat η)
    (hnonzero : Assumptions.LodNondegeneracy Phat phat)
    (_hnondeg : Assumptions.LodCovariateNondegeneracy K)
    (hNonconst : ¬ ∃ a : ℝ, ∀ᵐ x ∂ateCubeReference K, lodContrast phat x = a) :
    ∃ r : ℝ, 0 < r ∧ r ≤ l / 2 ∧
    let p := binaryPresentation (ateCubeReference K) Phat phat
    let q := applicationDensity ((ateCubeReference K).prod (Measure.count : Measure Bool))
      (fun _ => True)
    let laws := binaryLocalLaws (ateCubeReference K) phat r l u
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
  classical
  let μX := ateCubeReference K
  let : IsProbabilityMeasure μX := AteCubeComponents.reference_probability K
  let r := l/2
  have hr : 0 < r := half_pos hb.2.1
  refine ⟨r,hr,le_rfl,?_⟩
  dsimp only
  let p := binaryPresentation μX Phat phat
  let q := applicationDensity (μX.prod (Measure.count : Measure Bool)) (fun _ => True)
  let γ := fun P => Definitions.selectedGamma lodGammaSlice (p P)
  let α := fun P Q => Definitions.selectedAlpha binaryAlphaSlice (p P) (q Q)
  let χIntegral := Definitions.CsTargetFunctional armContrastMap γ
  let model := noShiftLocalModel (binaryLocalLaws μX phat r l u)
  have hNontrivial := LodCubeComponents.reference_cond_space_nontrivial K hK
  obtain ⟨C,hC,hRate⟩ := concrete_integral_lower_rate_all_radii μX Phat phat l u r (3/4)
    hb hr hnonzero hNontrivial (by norm_num [Assumptions.ExamplesQuantileLevel]) hNonconst
  refine ⟨C/4,by positivity,?_⟩
  intro εγ εα hRegime
  obtain ⟨N,hLarge⟩ := hRate εγ εα hRegime
  refine ⟨N,?_⟩
  intro n hn hnPos
  have hQuant := hLarge n hn hnPos
  simp only [csRiskAt,dif_pos hnPos,ite_true] at hQuant
  let classOfLaws := fittedUncertaintyClass model γ α (γ Phat) (α Phat (trainingMarginal Phat)) (εγ n) (εα n)
  have hGraph : ∀ PQ ∈ classOfLaws,PQ.2=trainingMarginal PQ.1 := fun PQ hPQ => hPQ.1.2
  have hTarget : ∀ PQ ∈ classOfLaws,χIntegral PQ.1 PQ.2=Definitions.LodTarget μX PQ.1 := by
    intro PQ hPQ
    exact (LodTargetSliceComponents.concrete_lod_target_agreement μX Phat phat hb.1 l u r PQ hPQ.1).symm
  have hExpected := ExpectedRiskComponents.cs_quantile_le_single_expected_on_graph χIntegral
    (Definitions.LodTarget μX) trainingMarginal n hnPos classOfLaws hGraph hTarget
  have hScale : ENNReal.ofReal ((C/4)*((εγ n : ℝ)^2+(εγ n : ℝ)*(εα n : ℝ)+(Real.sqrt n)⁻¹))=
      ENNReal.ofReal (1/4 : ℝ)*ENNReal.ofReal (C*((εγ n : ℝ)*(εα n : ℝ)+(εγ n : ℝ)^2+(Real.sqrt n)⁻¹)) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/4)]
    congr 1
    ring
  rw [hScale]
  exact (mul_le_mul_right hQuant _).trans hExpected

end Papers.GeneralFunctional.LodFloorFree
