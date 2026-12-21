module

public import Papers.GeneralFunctional.AttSuppliedDensityComponents
public import Papers.GeneralFunctional.AttScoreComponents
public import Papers.GeneralFunctional.AttReweightingPath
public import Papers.GeneralFunctional.WeightedResidual
public import Papers.GeneralFunctional.Helpers.ReweightingDirection
public import Papers.GeneralFunctional.Helpers.ParametricRatePreservingStrict
public import Papers.GeneralFunctional.Helpers.ConcreteFloorFree

/-!
# Treated-population example: lower rate for all vanishing radii

If the product of the anchor's propensity score and control regression is not almost everywhere
an affine function of the propensity score, covariate reweighting gives a nuisance-preserving
parametric direction, and the lower rate for the control-mean target of the treated-population
example holds without the floor on the radii.
Source: `sections/main/examples.tex`, treated-population example, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AttFloorFree
open AEParametricRatePreserving
open Papers.GeneralFunctional.AttRateTransportComponents

variable {X : Type*} [MeasurableSpace X]

/-- [The integral of a function over the four points of two binary coordinates is the sum of its
four values](goal). -/
lemma count_bool_pair_integral (f : Bool × Bool → ℝ) :
    (∫ w, f w ∂(Measure.count : Measure (Bool × Bool))) =
      f (false,false) + f (false,true) + f (true,false) + f (true,true) := by
  rw [integral_count,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  ring

/-- If [the minimax risk of one problem at every pair of radii and sample size is at most that of
another](hyp:hRisk) and [the first has the lower rate for all vanishing radii](hyp:hRate), then
[so does the second](goal). -/
lemma all_radii_of_risk_le {Z W Z' W' : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSpace Z'] [MeasurableSpace W']
    (χ : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → ℝ)
    (γ : ProbabilityMeasure (Z × W) → Z → ℝ)
    (α : ProbabilityMeasure (Z × W) → ProbabilityMeasure Z → Z → ℝ)
    (model : Set (ProbabilityMeasure (Z × W) × ProbabilityMeasure Z))
    (P : ProbabilityMeasure (Z × W)) (Q : ProbabilityMeasure Z)
    (χ' : ProbabilityMeasure (Z' × W') → ProbabilityMeasure Z' → ℝ)
    (γ' : ProbabilityMeasure (Z' × W') → Z' → ℝ)
    (α' : ProbabilityMeasure (Z' × W') → ProbabilityMeasure Z' → Z' → ℝ)
    (model' : Set (ProbabilityMeasure (Z' × W') × ProbabilityMeasure Z'))
    (P' : ProbabilityMeasure (Z' × W')) (Q' : ProbabilityMeasure Z')
    (ξ : ℝ) (hξ : 0 < ξ ∧ ξ < 1) (quadratic : Bool)
    (hRisk : ∀ (eg ea : ℝ≥0) (n : ℕ) (hn : 0 < n),
      Definitions.CsMinimaxRisk χ' n hn ξ hξ
        (fittedUncertaintyClass model' γ' α' (γ' P') (α' P' Q') eg ea) ≤
      Definitions.CsMinimaxRisk χ n hn ξ hξ
        (fittedUncertaintyClass model γ α (γ P) (α P Q) eg ea))
    (hRate : ConcreteLowerRateAllRadii χ' γ' α' model' P' Q' ξ hξ quadratic) :
    ConcreteLowerRateAllRadii χ γ α model P Q ξ hξ quadratic := by
  obtain ⟨C,hC,h⟩ := hRate
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := h εγ εα hV
  refine ⟨N₀,fun n hn hpos => ?_⟩
  have hB := hN₀ n hn hpos
  simp only [csRiskAt,dif_pos hpos] at hB ⊢
  exact hB.trans (hRisk _ _ n hpos)

set_option maxHeartbeats 3200000 in
-- the proof assembles the multiplier, the feasible path and the invariance of the nuisances
/-- Under [the anchor conditions of the treated-population example](hyp:hp,hc,hOverlap,hBounds,hr),
if [the product of the anchor's propensity score and control regression is not almost everywhere
an affine function of the propensity score](hyp:hNonconst), [the lifted model has a
nuisance-preserving parametric direction](goal). -/
lemma att_reweighting_direction
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (c l u r : ℝ) (hc : Assumptions.AttConstant c)
    (hOverlap : Assumptions.AttAnchorOverlap (fun o => phat (o.1.1,(o.1.2,o.2))) c)
    {qWitness : X → ℝ}
    (hBounds : Assumptions.AttAnchorMarginalBounds (fun o => phat (o.1.1,(o.1.2,o.2)))
      qWitness l u)
    (hr : 0 < r)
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
    let χ := Definitions.CsTargetFunctional (fun z h => h z) γ
    NuisancePreservingParametricDirection μX (Measure.count : Measure PUnit.{1})
      (Measure.count : Measure (Bool × Bool)) p q Phat Qhat
      (ReferenceDirectionNormComponents.referenceDensityGauge
        ((μX.prod (Measure.count : Measure PUnit.{1})).prod
          (Measure.count : Measure (Bool × Bool))))
      (ReferenceDirectionNormComponents.referenceDensityGauge
        (μX.prod (Measure.count : Measure PUnit.{1})))
      attGammaSlice attAlphaSlice χ model := by
  classical
  intro ell Phat Qhat p q model γ χ
  let μ := μX.prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{1})
  let μL := ν.prod (Measure.count : Measure (Bool × Bool))
  have hell : 0 < ell := mul_pos hBounds.1 (sq_pos_of_pos hc.1)
  have hPoint : ∀ o, ell ≤ phat o ∧ phat o ≤ u :=
    AttLiftedFeasibilityComponents.original_anchor_cell_bounds phat _ c l u hc hOverlap hBounds
  have hpos : ∀ o, 0 < phat o := fun o => hell.trans_le (hPoint o).1
  obtain ⟨o₀⟩ := P.nonempty
  have hu : 0 < u := (hpos o₀).trans_le (hPoint o₀).2
  have hcell : ∀ dy : Bool × Bool, Measurable (fun x : X => phat (x,dy)) := fun dy =>
    hp.1.comp (measurable_id.prodMk measurable_const)
  let p' : (X × Bool) × Bool → ℝ := fun o => phat (o.1.1,(o.1.2,o.2))
  let C0 : X → ℝ := fun x => phat (x,(false,false)) + phat (x,(false,true))
  let T : X → ℝ := fun x => phat (x,(true,false)) + phat (x,(true,true))
  let w : X → ℝ := fun x => C0 x + T x
  let g0 : X → ℝ := fun x => phat (x,(false,true)) / C0 x
  let a : X → ℝ := binaryPropensity p'
  let b : X → ℝ := fun x => binaryPropensity p' x * binaryArmMean p' false x
  have haEq : a = fun x => T x / w x := rfl
  have hbEq : b = fun x => T x / w x * g0 x := rfl
  have hC0B : ∀ x, 2*ell ≤ C0 x ∧ C0 x ≤ 2*u := fun x =>
    ⟨by change 2*ell ≤ phat (x,(false,false)) + phat (x,(false,true))
        linarith [(hPoint (x,(false,false))).1,(hPoint (x,(false,true))).1],
     by change phat (x,(false,false)) + phat (x,(false,true)) ≤ 2*u
        linarith [(hPoint (x,(false,false))).2,(hPoint (x,(false,true))).2]⟩
  have hTB : ∀ x, 2*ell ≤ T x ∧ T x ≤ 2*u := fun x =>
    ⟨by change 2*ell ≤ phat (x,(true,false)) + phat (x,(true,true))
        linarith [(hPoint (x,(true,false))).1,(hPoint (x,(true,true))).1],
     by change phat (x,(true,false)) + phat (x,(true,true)) ≤ 2*u
        linarith [(hPoint (x,(true,false))).2,(hPoint (x,(true,true))).2]⟩
  have hwB : ∀ x, 4*ell ≤ w x ∧ w x ≤ 4*u := fun x =>
    ⟨by change 4*ell ≤ C0 x + T x
        linarith [(hC0B x).1,(hTB x).1],
     by change C0 x + T x ≤ 4*u
        linarith [(hC0B x).2,(hTB x).2]⟩
  have hwpos : ∀ x, 0 < w x := fun x => (by positivity : (0 : ℝ) < 4*ell).trans_le (hwB x).1
  have hC0pos : ∀ x, 0 < C0 x := fun x => (by positivity : (0 : ℝ) < 2*ell).trans_le (hC0B x).1
  have hTnn : ∀ x, 0 ≤ T x := fun x => (by positivity : (0 : ℝ) ≤ 2*ell).trans (hTB x).1
  have hTw : ∀ x, T x ≤ w x := fun x => by
    change T x ≤ C0 x + T x
    linarith [(hC0pos x).le]
  have hg0B : ∀ x, 0 ≤ g0 x ∧ g0 x ≤ 1 := fun x =>
    ⟨div_nonneg (hpos _).le (hC0pos x).le,(div_le_one (hC0pos x)).mpr (by
      change phat (x,(false,true)) ≤ phat (x,(false,false)) + phat (x,(false,true))
      linarith [(hpos (x,(false,false))).le])⟩
  have hπB : ∀ x, 0 ≤ T x / w x ∧ T x / w x ≤ 1 := fun x =>
    ⟨div_nonneg (hTnn x) (hwpos x).le,(div_le_one (hwpos x)).mpr (hTw x)⟩
  have hC0M : Measurable C0 := (hcell _).add (hcell _)
  have hTM : Measurable T := (hcell _).add (hcell _)
  have hwM : Measurable w := hC0M.add hTM
  have hg0M : Measurable g0 := (hcell _).div hC0M
  have haM : Measurable a := by
    rw [haEq]
    exact hTM.div hwM
  have hbM : Measurable b := by
    rw [hbEq]
    exact (hTM.div hwM).mul hg0M
  have haB : ∀ x, |a x| ≤ 1 := fun x => by
    change |T x / w x| ≤ 1
    rw [abs_of_nonneg (hπB x).1]
    exact (hπB x).2
  have hbB : ∀ x, |b x| ≤ 1 := fun x => by
    change |T x / w x * g0 x| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hπB x).1 (hg0B x).1)]
    have h := mul_le_mul (hπB x).2 (hg0B x).2 (hg0B x).1 zero_le_one
    linarith
  obtain ⟨c₀,c₁,hR1,hR2,hR3⟩ := WeightedResidual.weighted_residual μX w a b (4*ell) (4*u) 1 1
    (by positivity) hwM hwB haM haB hbM hbB hNonconst
  let ψ : X → ℝ := fun x => b x - c₀ - c₁ * a x
  have hψM : Measurable ψ := (hbM.sub measurable_const).sub (haM.const_mul c₁)
  let B := 1 + |c₀| + |c₁| + 1
  have hBpos : 0 < B := by positivity
  have hψB : ∀ x, |ψ x| ≤ B := by
    intro x
    have h1 := abs_sub (b x - c₀) (c₁ * a x)
    have h2 := abs_sub (b x) c₀
    have h3 : |c₁ * a x| ≤ |c₁| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (haB x)
    change |b x - c₀ - c₁ * a x| ≤ 1 + |c₀| + |c₁| + 1
    linarith [hbB x]
  have haw : ∀ x, a x * w x = T x := fun x => by
    change T x / w x * w x = T x
    exact div_mul_cancel₀ _ (hwpos x).ne'
  have hbw : ∀ x, b x * w x = T x * g0 x := fun x => by
    change T x / w x * g0 x * w x = T x * g0 x
    rw [mul_right_comm,div_mul_cancel₀ _ (hwpos x).ne']
  have hC1 : (∫ o, ψ o.1 * phat o ∂(μX.prod (Measure.count : Measure (Bool × Bool)))) = 0 := by
    have hInt : Integrable (fun o : X × (Bool × Bool) => ψ o.1 * phat o)
        (μX.prod (Measure.count : Measure (Bool × Bool))) :=
      Integrable.of_bound ((hψM.comp measurable_fst).mul hp.1).aestronglyMeasurable (B*u)
        (ae_of_all _ fun o => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hpos o).le]
          exact mul_le_mul (hψB o.1) (hPoint o).2 (hpos o).le hBpos.le)
    rw [integral_prod _ hInt]
    have hfun : (fun x => ∫ y, ψ (x,y).1 * phat (x,y) ∂(Measure.count : Measure (Bool × Bool))) =
        fun x => (b x - c₀ - c₁ * a x) * w x := by
      funext x
      rw [count_bool_pair_integral]
      change ψ x * phat (x,(false,false)) + ψ x * phat (x,(false,true)) +
          ψ x * phat (x,(true,false)) + ψ x * phat (x,(true,true)) =
        ψ x * (phat (x,(false,false)) + phat (x,(false,true)) +
          (phat (x,(true,false)) + phat (x,(true,true))))
      ring
    rw [hfun]
    exact hR1
  have hC2 : (∫ x, ψ x * (phat (x,(true,false)) + phat (x,(true,true))) ∂μX) = 0 := by
    have hfun : (fun x => ψ x * (phat (x,(true,false)) + phat (x,(true,true)))) =
        fun x => (b x - c₀ - c₁ * a x) * (a x * w x) := by
      funext x
      rw [haw]
    rw [hfun]
    exact hR2
  have hJoint := AttReweightingPath.reweighting_lifted_joint_perturbation μX P phat hp ell u r B
    hell hr hBpos hPoint ψ hψM hψB hC1 hC2
  let m := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
  have hposP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true} :=
    AttLawComponents.represented_treated_positive μX P phat hp (ae_of_all _ hpos)
  have hm : 0 < m := ENNReal.toReal_pos hposP.ne' (measure_ne_top _ _)
  let pL : (X × PUnit.{1}) × (Bool × Bool) → ℝ := fun o => phat (o.1.1,o.2)
  let k : X × PUnit.{1} → ℝ := fun z => T z.1 / m
  let F : X × PUnit.{1} → ℝ := fun z => g0 z.1
  have hSelf : p Phat = pL :=
    AttUniformNuisanceComponents.absent_anchor_value μX _ (fun _ => True) P phat
  have hqP := AttTargetDensityComponents.target_represents μX P phat hp hposP
  have hqPL : RepresentsDensity ν Qhat k :=
    AttPresentationComponents.target_density_lift μX (attTargetLaw P) _ hqP
  have hkAE : k =ᵐ[ν] q Qhat :=
    (ApplicationDensityComponents.application_density_ae ν (fun _ => True) Qhat k hqPL).symm
  have hkB : ∀ z, 0 ≤ k z ∧ k z ≤ 2*u/m := fun z =>
    ⟨div_nonneg (hTnn z.1) hm.le,div_le_div_of_nonneg_right (hTB z.1).2 hm.le⟩
  have hkM : Measurable k := (hTM.comp measurable_fst).div_const m
  have hgLM : Measurable (fun o : (X × PUnit.{1}) × (Bool × Bool) => ψ o.1.1 * pL o) :=
    (hψM.comp (measurable_fst.comp measurable_fst)).mul
      (hp.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hgKM : Measurable (fun z : X × PUnit.{1} => ψ z.1 * k z) :=
    (hψM.comp measurable_fst).mul hkM
  have hFinite : FiniteRawDirection μL ν
      (ReferenceDirectionNormComponents.referenceDensityGauge μL)
      (ReferenceDirectionNormComponents.referenceDensityGauge ν)
      (fun o => ψ o.1.1 * pL o,fun z => ψ z.1 * k z) :=
    AteRawDirectionComponents.bounded_direction_finite_gauge μL ν
      (fun o => ψ o.1.1 * pL o,fun z => ψ z.1 * k z) hgLM hgKM (max (B*u) (B*(2*u/m)))
      (ae_of_all _ fun o => by
        change |ψ o.1.1 * phat (o.1.1,o.2)| ≤ _
        rw [abs_mul,abs_of_nonneg (hpos _).le]
        exact (mul_le_mul (hψB o.1.1) (hPoint _).2 (hpos _).le hBpos.le).trans (le_max_left _ _))
      (ae_of_all _ fun z => by
        change |ψ z.1 * k z| ≤ _
        rw [abs_mul,abs_of_nonneg (hkB z).1]
        exact (mul_le_mul (hψB z.1) (hkB z).2 (hkB z).1 hBpos.le).trans (le_max_right _ _))
  have hPmem : P ∈ applicationLawClass μ (fun _ => True) phat r (ell/2) (2*u) :=
    ⟨phat,hp,trivial,
      AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ _ _ r
        (ae_of_all _ fun o => by
          rw [sub_self,abs_zero]
          exact hr.le),
      ae_of_all _ fun o => ⟨by linarith [(hPoint o).1],by linarith [(hPoint o).2]⟩⟩
  have hAnchor : (Phat,Qhat) ∈ model := ⟨P,hPmem,rfl,rfl⟩
  have hModelRep : ∀ R S, (R,S) ∈ model →
      RepresentsDensity μL R (p R) ∧ RepresentsDensity ν S (q S) := fun R S hRS =>
    have h := AttPresentationComponents.att_lifted_candidate_admissible μX P phat hp r (ell/2)
      (2*u) (half_pos hell) R S hRS
    ⟨h.2.1,h.2.2.1⟩
  have hScale0 : ∀ s : X → ℝ, (∀ x, 0 < s x) → ∀ R S,
      p R =ᵐ[μL] (fun o => s o.1.1 * pL o) →
      q S =ᵐ[ν] (fun z => s z.1 * q Qhat z) →
      Definitions.selectedGamma attGammaSlice (p R) =ᵐ[ν]
        Definitions.selectedGamma attGammaSlice pL ∧
      Definitions.selectedAlpha attAlphaSlice (p R) (q S) =ᵐ[ν]
        Definitions.selectedAlpha attAlphaSlice pL (q Qhat) := by
    intro s hs R S hpR hqS
    have hcells : ∀ᵐ z ∂ν, ∀ dy : Bool × Bool, p R (z,dy) = s z.1 * pL (z,dy) :=
      (Measure.ae_ae_of_ae_prod hpR).mono fun z hz => Measure.ae_count_iff.mp hz
    constructor
    · filter_upwards [hcells] with z hz
      obtain ⟨x,⟨⟩⟩ := z
      have h1 : p R ((x,PUnit.unit),(false,true)) = s x * phat (x,(false,true)) :=
        hz (false,true)
      have h0 : p R ((x,PUnit.unit),(false,false)) = s x * phat (x,(false,false)) :=
        hz (false,false)
      change p R ((x,PUnit.unit),(false,true)) /
          (p R ((x,PUnit.unit),(false,false)) + p R ((x,PUnit.unit),(false,true))) =
        phat (x,(false,true)) / (phat (x,(false,false)) + phat (x,(false,true)))
      rw [h1,h0,← mul_add,mul_div_mul_left _ _ (hs x).ne']
    · filter_upwards [hcells,hqS] with z hz hq
      obtain ⟨x,⟨⟩⟩ := z
      have h1 : p R ((x,PUnit.unit),(false,true)) = s x * phat (x,(false,true)) :=
        hz (false,true)
      have h0 : p R ((x,PUnit.unit),(false,false)) = s x * phat (x,(false,false)) :=
        hz (false,false)
      have hq' : q S (x,PUnit.unit) = s x * q Qhat (x,PUnit.unit) := hq
      change q S (x,PUnit.unit) /
          (p R ((x,PUnit.unit),(false,false)) + p R ((x,PUnit.unit),(false,true))) =
        q Qhat (x,PUnit.unit) / (phat (x,(false,false)) + phat (x,(false,true)))
      rw [h1,h0,hq',← mul_add,mul_div_mul_left _ _ (hs x).ne']
  have hFeq : Definitions.selectedGamma attGammaSlice pL = F := rfl
  have hFM : Measurable F := hg0M.comp measurable_fst
  have hFB : ∀ z, |F z| ≤ 1 := fun z => by
    change |g0 z.1| ≤ 1
    rw [abs_of_nonneg (hg0B z.1).1]
    exact (hg0B z.1).2
  have hκ : (∫ z, F z * (ψ z.1 * k z) ∂(μX.prod (Measure.count : Measure PUnit.{1}))) ≠ 0 := by
    have hmap := integral_map (μ := μX) (φ := fun x : X => (x,PUnit.unit.{1}))
      (f := fun z : X × PUnit.{1} => F z * (ψ z.1 * k z))
      (measurable_id.prodMk measurable_const).aemeasurable
      (hFM.mul hgKM).aestronglyMeasurable
    rw [← AttPresentationComponents.target_reference μX,hmap]
    have hfun : (fun x : X => F (x,PUnit.unit) * (ψ x * k (x,PUnit.unit))) =
        fun x => m⁻¹ * ((b x - c₀ - c₁ * a x) * (b x * w x)) := by
      funext x
      rw [hbw]
      change g0 x * (ψ x * (T x / m)) = m⁻¹ * (ψ x * (T x * g0 x))
      ring
    rw [hfun,integral_const_mul]
    exact mul_ne_zero (inv_ne_zero hm.ne') hR3
  exact ReweightingDirection.preserving_direction_of_reweighting
    μX (Measure.count : Measure PUnit.{1}) (Measure.count : Measure (Bool × Bool)) p q model
    Phat Qhat
    (ReferenceDirectionNormComponents.referenceDensityGauge μL)
    (ReferenceDirectionNormComponents.referenceDensityGauge ν)
    attGammaSlice attAlphaSlice χ ψ k F B 1 hψM hψB
    (by rw [hSelf]; exact hFinite)
    (by rw [hSelf]; exact hJoint)
    hkAE hAnchor hModelRep
    (by
      intro s _hsm hs R S _hRS hpR hqS
      rw [hSelf] at hpR ⊢
      exact hScale0 s hs R S hpR hqS)
    (by
      intro R S hRS hγ
      rw [hSelf,hFeq] at hγ
      have hrep := (hModelRep R S hRS).2
      have hAC : (S : Measure (X × PUnit.{1})) ≪ ν := by
        rw [← hrep.2.2]
        exact withDensity_absolutelyContinuous _ _
      change (∫ z, Definitions.selectedGamma attGammaSlice (p R) z ∂(S : Measure (X × PUnit.{1}))) =
        ∫ z, F z ∂(S : Measure (X × PUnit.{1}))
      exact integral_congr_ae (hAC.ae_le hγ))
    hFM hFB hκ

end Papers.GeneralFunctional.AttFloorFree
