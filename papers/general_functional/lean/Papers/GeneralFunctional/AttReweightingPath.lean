module

public import Papers.GeneralFunctional.AttLiftedFeasibilityComponents
public import Papers.GeneralFunctional.AttUniformNuisanceComponents
public import Papers.GeneralFunctional.AteRawDirectionComponents

/-!
# Treated-population example: the covariate-reweighting path

Multiplying the anchor density by `1 + t ψ(x)`, with `ψ` bounded and orthogonal to the covariate
mass and to the treated mass, keeps the law in the local class, leaves the probability of
treatment unchanged, and multiplies the treated-covariate density by the same factor.  This gives
a feasible joint perturbation of the lifted model of the treated-population example.
Source: `sections/main/examples.tex`, treated-population example, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AttReweightingPath

variable {X : Type*} [MeasurableSpace X]

/-- If [one probability law equals another plus a nonzero multiple of a signed
measure](hyp:ht,h), [the signed measure has total mass zero](goal). -/
lemma signed_mass_zero_of_path {E : Type*} [MeasurableSpace E] (P R : ProbabilityMeasure E)
    (G : SignedMeasure E) (t : ℝ) (ht : t ≠ 0)
    (h : (R : Measure E).toSignedMeasure = (P : Measure E).toSignedMeasure + t • G) :
    G Set.univ = 0 := by
  have h1 := congrArg (fun S : SignedMeasure E => S Set.univ) h
  simp only [VectorMeasure.add_apply,VectorMeasure.smul_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at h1
  have h2 : t = 0 ∨ G Set.univ = 0 := by simpa using h1
  exact h2.resolve_left ht

set_option maxHeartbeats 3200000 in
-- the proof constructs the perturbed law and its treated-covariate law explicitly
/-- For [an anchor law whose density lies between two positive constants](hyp:hp,hl,hpBox),
[a positive locality radius](hyp:hr) and [a bounded measurable covariate multiplier](hyp:hB,hψ,hψB)
[orthogonal to the anchor density](hyp:hC1) and [to the treated mass](hyp:hC2), [the direction
that multiplies the anchor density and the treated-covariate density by the multiplier is a
feasible joint perturbation of the lifted model](goal). -/
lemma reweighting_lifted_joint_perturbation
    (μX : Measure X) [IsProbabilityMeasure μX]
    (P : ProbabilityMeasure (X × (Bool × Bool))) (phat : X × (Bool × Bool) → ℝ)
    (hp : RepresentsDensity (μX.prod (Measure.count : Measure (Bool × Bool))) P phat)
    (l u r B : ℝ) (hl : 0 < l) (hr : 0 < r) (hB : 0 < B)
    (hpBox : ∀ o, l ≤ phat o ∧ phat o ≤ u)
    (ψ : X → ℝ) (hψ : Measurable ψ) (hψB : ∀ x, |ψ x| ≤ B)
    (hC1 : (∫ o, ψ o.1 * phat o ∂(μX.prod (Measure.count : Measure (Bool × Bool)))) = 0)
    (hC2 : (∫ x, ψ x * (phat (x,(true,false)) + phat (x,(true,true))) ∂μX) = 0) :
    Definitions.JointPerturbation
      ((μX.prod (Measure.count : Measure PUnit.{1})).prod (Measure.count : Measure (Bool × Bool)))
      (μX.prod (Measure.count : Measure PUnit.{1}))
      (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat)
      (applicationDensity (μX.prod (Measure.count : Measure PUnit.{1})) (fun _ => True))
      (absentModel (applicationLawClass (μX.prod (Measure.count : Measure (Bool × Bool)))
        (fun _ => True) phat r (l/2) (2*u)) attTargetLaw)
      (liftAbsentLaw P) (liftAbsentTarget (attTargetLaw P))
      (((μX.prod (Measure.count : Measure PUnit.{1})).prod
        (Measure.count : Measure (Bool × Bool))).withDensityᵥ
          (fun o => ψ o.1.1 * phat (o.1.1,o.2)))
      ((μX.prod (Measure.count : Measure PUnit.{1})).withDensityᵥ (fun z => ψ z.1 *
        ((phat (z.1,(true,false)) + phat (z.1,(true,true))) /
          ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal))) := by
  classical
  let μ := μX.prod (Measure.count : Measure (Bool × Bool))
  let ν := μX.prod (Measure.count : Measure PUnit.{1})
  let μL := ν.prod (Measure.count : Measure (Bool × Bool))
  let g : X × (Bool × Bool) → ℝ := fun o => ψ o.1 * phat o
  let m := ((P : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal
  let T : X → ℝ := fun x => phat (x,(true,false)) + phat (x,(true,true))
  let kL : X × PUnit.{1} → ℝ := fun z => T z.1 / m
  let pL : (X × PUnit.{1}) × (Bool × Bool) → ℝ := fun o => phat (o.1.1,o.2)
  let gL : (X × PUnit.{1}) × (Bool × Bool) → ℝ := fun o => ψ o.1.1 * phat (o.1.1,o.2)
  let gK : X × PUnit.{1} → ℝ := fun z => ψ z.1 * kL z
  obtain ⟨o₀⟩ := P.nonempty
  have hu : 0 < u := hl.trans_le ((hpBox o₀).1.trans (hpBox o₀).2)
  have hphat0 : ∀ o, 0 ≤ phat o := fun o => hl.le.trans (hpBox o).1
  let Bg := B * u
  have hBg : 0 < Bg := mul_pos hB hu
  have hgB : ∀ o, |g o| ≤ Bg := fun o => by
    change |ψ o.1 * phat o| ≤ B * u
    rw [abs_mul,abs_of_nonneg (hphat0 o)]
    exact mul_le_mul (hψB o.1) (hpBox o).2 (hphat0 o) hB.le
  have hgm : Measurable g := (hψ.comp measurable_fst).mul hp.1
  have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable Bg
    (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hgB o)
  have hg0 : (μ.withDensityᵥ g) Set.univ = 0 := by
    rw [withDensityᵥ_apply hgi MeasurableSet.univ,Measure.restrict_univ]
    exact hC1
  have hPosAE : ∀ᵐ o ∂μ, 0 < phat o := ae_of_all _ fun o => hl.trans_le (hpBox o).1
  have hposP : 0 < (P : Measure (X × (Bool × Bool))) {o | o.2.1 = true} :=
    AttLawComponents.represented_treated_positive μX P phat hp hPosAE
  have hm : 0 < m := ENNReal.toReal_pos hposP.ne' (measure_ne_top _ _)
  have hTm : Measurable T := (hp.1.comp (measurable_id.prodMk measurable_const)).add
    (hp.1.comp (measurable_id.prodMk measurable_const))
  have hTB : ∀ x, 0 ≤ T x ∧ T x ≤ 2*u := fun x =>
    ⟨add_nonneg (hphat0 _) (hphat0 _),by
      change phat (x,(true,false)) + phat (x,(true,true)) ≤ 2*u
      linarith [(hpBox (x,(true,false))).2,(hpBox (x,(true,true))).2]⟩
  have hTI : Integrable T μX := Integrable.of_bound hTm.aestronglyMeasurable (2*u)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hTB x).1]
      exact (hTB x).2)
  have hψTI : Integrable (fun x => ψ x * T x) μX :=
    Integrable.of_bound (hψ.mul hTm).aestronglyMeasurable (B*(2*u)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hTB x).1]
      exact mul_le_mul (hψB x) (hTB x).2 (hTB x).1 hB.le)
  have hmP : m = ∫ x, T x ∂μX :=
    AttTargetDensityComponents.treated_mass_eq_integral μX P phat hp hposP
  let ct := min (l/2) r/(4*Bg)
  have hct : 0 < ct := div_pos (lt_min (half_pos hl) hr) (by positivity)
  have hkLB : ∀ z, 0 ≤ kL z ∧ kL z ≤ 2*u/m := fun z =>
    ⟨div_nonneg (hTB z.1).1 hm.le,div_le_div_of_nonneg_right (hTB z.1).2 hm.le⟩
  have hkLm : Measurable kL := (hTm.comp measurable_fst).div_const m
  have hgKm : Measurable gK := (hψ.comp measurable_fst).mul hkLm
  have hgKB : ∀ z, |gK z| ≤ B*(2*u/m) := fun z => by
    change |ψ z.1 * kL z| ≤ _
    rw [abs_mul,abs_of_nonneg (hkLB z).1]
    exact mul_le_mul (hψB z.1) (hkLB z).2 (hkLB z).1 hB.le
  have hgKI : Integrable gK ν := Integrable.of_bound hgKm.aestronglyMeasurable _
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hgKB z)
  have hgLm : Measurable gL := (hψ.comp (measurable_fst.comp measurable_fst)).mul
    (hp.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hgLB : ∀ o, |gL o| ≤ Bg := fun o => hgB (o.1.1,o.2)
  have hgLI : Integrable gL μL := Integrable.of_bound hgLm.aestronglyMeasurable Bg
    (ae_of_all _ fun o => by simpa only [Real.norm_eq_abs] using hgLB o)
  have hBaseLift : RepresentsDensity μL (liftAbsentLaw P) pL :=
    AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) P phat hp
  have hqP := AttTargetDensityComponents.target_represents μX P phat hp hposP
  have hqPL : RepresentsDensity ν (liftAbsentTarget (attTargetLaw P)) kL :=
    AttPresentationComponents.target_density_lift μX (attTargetLaw P) _ hqP
  have hSelf : absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
      (liftAbsentLaw P) = pL :=
    AttUniformNuisanceComponents.absent_anchor_value μX _ (fun _ => True) P phat
  have hPath : ∀ t : ℝ, |t| ≤ ct → ∃ R : ProbabilityMeasure (X × (Bool × Bool)),
      (liftAbsentLaw R : Measure ((X × PUnit.{1}) × (Bool × Bool))).toSignedMeasure =
        (liftAbsentLaw P : Measure ((X × PUnit.{1}) × (Bool × Bool))).toSignedMeasure +
          t • μL.withDensityᵥ gL ∧
      (liftAbsentTarget (attTargetLaw R) : Measure (X × PUnit.{1})).toSignedMeasure =
        (liftAbsentTarget (attTargetLaw P) : Measure (X × PUnit.{1})).toSignedMeasure +
          t • ν.withDensityᵥ gK ∧
      (liftAbsentLaw R,liftAbsentTarget (attTargetLaw R)) ∈
        absentModel (applicationLawClass μ (fun _ => True) phat r (l/2) (2*u)) attTargetLaw ∧
      densityDistance μL
        (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
          (liftAbsentLaw R))
        (absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat
          (liftAbsentLaw P)) < ⊤ ∧
      densityDistance ν
        (applicationDensity ν (fun _ => True) (liftAbsentTarget (attTargetLaw R)))
        (applicationDensity ν (fun _ => True) (liftAbsentTarget (attTargetLaw P))) < ⊤ := by
    intro t ht
    have h0 : |(0 : ℝ)| ≤ ct := by simpa using hct.le
    have hBox : ∀ o, l/2 ≤ phat o + t*g o + 0*g o ∧ phat o + t*g o + 0*g o ≤ 2*u ∧
        |phat o + t*g o + 0*g o - phat o| ≤ r := fun o =>
      AteDirectionFeasibilityComponents.two_parameter_density_box l u r Bg (phat o) (g o) (g o)
        t 0 hl hr hBg (hpBox o) (hgB o) (hgB o) ht h0
    obtain ⟨R,_hRs,hRep⟩ := AteDirectionFeasibilityComponents.two_parameter_probability μ P phat
      g g hp hgm hgi hgm hgi hg0 hg0 t 0
      (ae_of_all _ fun o => (half_pos hl).le.trans (hBox o).1)
    let f := Definitions.twoParameterDensity phat g g t 0
    have hfBox : ∀ o, l/2 ≤ f o ∧ f o ≤ 2*u ∧ |f o - phat o| ≤ r := hBox
    have hDist : densityDistance μ f phat ≤ ENNReal.ofReal r :=
      AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μ _ _ r
        (ae_of_all _ fun o => (hfBox o).2.2)
    have hMem : R ∈ applicationLawClass μ (fun _ => True) phat r (l/2) (2*u) :=
      ⟨f,hRep,trivial,hDist,ae_of_all _ fun o => ⟨(hfBox o).1,(hfBox o).2.1⟩⟩
    have hposR : 0 < (R : Measure (X × (Bool × Bool))) {o | o.2.1 = true} :=
      AttLawComponents.represented_treated_positive μX R f hRep
        (ae_of_all _ fun o => (half_pos hl).trans_le (hfBox o).1)
    have hmR : ((R : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal = m := by
      rw [AttTargetDensityComponents.treated_mass_eq_integral μX R f hRep hposR]
      have hfun : (fun x => f (x,(true,false)) + f (x,(true,true))) =
          fun x => T x + t * (ψ x * T x) := by
        funext x
        change phat (x,(true,false)) + t*(ψ x * phat (x,(true,false))) +
            0*(ψ x * phat (x,(true,false))) +
          (phat (x,(true,true)) + t*(ψ x * phat (x,(true,true))) +
            0*(ψ x * phat (x,(true,true)))) =
          (phat (x,(true,false)) + phat (x,(true,true))) +
            t*(ψ x*(phat (x,(true,false)) + phat (x,(true,true))))
        ring
      have htψ : Integrable (fun x => t * (ψ x * T x)) μX := hψTI.const_mul t
      rw [hfun,integral_add hTI htψ,integral_const_mul]
      change (∫ x, T x ∂μX) +
        t * (∫ x, ψ x * (phat (x,(true,false)) + phat (x,(true,true))) ∂μX) = m
      rw [hC2,mul_zero,add_zero,← hmP]
    have hqR := AttTargetDensityComponents.target_represents μX R f hRep hposR
    have hqRL0 := AttPresentationComponents.target_density_lift μX (attTargetLaw R) _ hqR
    have hqEq : (fun z : X × PUnit.{1} => (f (z.1,(true,false)) + f (z.1,(true,true))) /
        ((R : Measure (X × (Bool × Bool))) {o | o.2.1 = true}).toReal) =
        Definitions.twoParameterDensity kL gK gK t 0 := by
      funext z
      rw [hmR]
      change (phat (z.1,(true,false)) + t*(ψ z.1 * phat (z.1,(true,false))) +
            0*(ψ z.1 * phat (z.1,(true,false))) +
          (phat (z.1,(true,true)) + t*(ψ z.1 * phat (z.1,(true,true))) +
            0*(ψ z.1 * phat (z.1,(true,true))))) / m =
        (phat (z.1,(true,false)) + phat (z.1,(true,true)))/m +
          t*(ψ z.1 * ((phat (z.1,(true,false)) + phat (z.1,(true,true)))/m)) +
          0*(ψ z.1 * ((phat (z.1,(true,false)) + phat (z.1,(true,true)))/m))
      ring
    have hqRL : RepresentsDensity ν (liftAbsentTarget (attTargetLaw R))
        (Definitions.twoParameterDensity kL gK gK t 0) := by
      rw [← hqEq]
      exact hqRL0
    have hQs := AttLiftedFeasibilityComponents.represented_two_parameter_signed ν
      (liftAbsentTarget (attTargetLaw P)) (liftAbsentTarget (attTargetLaw R)) kL gK gK t 0
      hqPL hqRL hgKI hgKI
    have hRepLift : RepresentsDensity μL (liftAbsentLaw R)
        (Definitions.twoParameterDensity pL gL gL t 0) :=
      AttPresentationComponents.joint_density_lift μX (Measure.count : Measure (Bool × Bool)) R f
        hRep
    have hPs := AttLiftedFeasibilityComponents.represented_two_parameter_signed μL
      (liftAbsentLaw P) (liftAbsentLaw R) pL gL gL t 0 hBaseLift hRepLift hgLI hgLI
    refine ⟨R,by simpa only [zero_smul,add_zero] using hPs,
      by simpa only [zero_smul,add_zero] using hQs,⟨R,hMem,rfl,rfl⟩,?_,?_⟩
    · have hSelR := AttPresentationComponents.absent_presentation_represents μX
        (Measure.count : Measure (Bool × Bool)) (fun _ => True) P phat hp R f hRep
      have hAE : absentPresentation μX (Measure.count : Measure (Bool × Bool)) (fun _ => True) P
          phat (liftAbsentLaw R) =ᵐ[μL] Definitions.twoParameterDensity pL gL gL t 0 :=
        (ApplicationDensityComponents.density_rn_toReal_ae μL _ _ hSelR).symm.trans
          (ApplicationDensityComponents.density_rn_toReal_ae μL _ _ hRepLift)
      rw [hSelf]
      have hD : densityDistance μL (Definitions.twoParameterDensity pL gL gL t 0) pL ≤
          ENNReal.ofReal r :=
        AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound μL _ _ r
          (ae_of_all _ fun o => (hfBox (o.1.1,o.2)).2.2)
      exact (eLpNorm_congr_ae (hAE.sub (EventuallyEq.refl _ pL))).trans_lt
        (hD.trans_lt ENNReal.ofReal_lt_top)
    · have hA1 := ApplicationDensityComponents.application_density_ae ν (fun _ => True) _ _ hqRL
      have hA2 := ApplicationDensityComponents.application_density_ae ν (fun _ => True) _ _ hqPL
      have hD : densityDistance ν (Definitions.twoParameterDensity kL gK gK t 0) kL ≤
          ENNReal.ofReal (|t| * (B*(2*u/m))) :=
        AteDirectionFeasibilityComponents.density_distance_le_of_ae_abs_bound ν _ _ _
          (ae_of_all _ fun z => by
            change |kL z + t * gK z + 0 * gK z - kL z| ≤ _
            have hE : kL z + t * gK z + 0 * gK z - kL z = t * gK z := by ring
            rw [hE,abs_mul]
            exact mul_le_mul_of_nonneg_left (hgKB z) (abs_nonneg _))
      exact (eLpNorm_congr_ae (hA1.sub hA2)).trans_lt (hD.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨R₀,hP₀,hQ₀,-⟩ := hPath ct (by rw [abs_of_pos hct])
  have hG0 : (μL.withDensityᵥ gL) Set.univ = 0 :=
    signed_mass_zero_of_path _ _ _ ct hct.ne' hP₀
  have hK0 : (ν.withDensityᵥ gK) Set.univ = 0 :=
    signed_mass_zero_of_path _ _ _ ct hct.ne' hQ₀
  have hFinite := AteRawDirectionComponents.bounded_direction_finite_gauge μL ν (gL,gK) hgLm hgKm
    (max Bg (B*(2*u/m))) (ae_of_all _ fun o => (hgLB o).trans (le_max_left _ _))
    (ae_of_all _ fun z => (hgKB z).trans (le_max_right _ _))
  have hDensity := AteRawDirectionComponents.finite_gauge_direction_mass_density μL ν (gL,gK)
    hFinite hG0 hK0
  refine ⟨hDensity,ct,hct,fun t ht => ?_⟩
  obtain ⟨R,h1,h2,h3,h4,h5⟩ := hPath t ht
  exact ⟨liftAbsentLaw R,liftAbsentTarget (attTargetLaw R),h1,h2,h3,h4,h5⟩

end Papers.GeneralFunctional.AttReweightingPath
