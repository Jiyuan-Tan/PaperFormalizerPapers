module

public import Papers.GeneralFunctional.Helpers.AEParametricRate

/-!
# Parametric lower rate without a floor on the radii

When the parametric direction leaves both selected nuisance versions unchanged along its
path (a nuisance-preserving direction), the two-point alternatives of the root-n lemma have
the anchor's nuisances exactly, so they lie in the fitted class for every pair of radii.
The chord, target separation, Hellinger calculation and two-point reduction are those of
`AEParametricRate.parametric_rootn_forχ`; only the membership step differs, and no nuisance
regularity or radius floor is used.
Source: `sections/appendix/sec_main_proof.tex`, Lemma `lemma:parametric-rootn`, second case.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.AEParametricRatePreserving
open ParametricPathComponents RieszExtensionTargetBackend

variable {Z₁ Z₂ W : Type*}
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace W]
  (μ₁ : Measure Z₁) (μ₂ : Measure Z₂) (μW : Measure W)
  [SigmaFinite μ₁] [SigmaFinite μ₂] [SigmaFinite μW]
  (M : Set (Z₂ × W → ℝ))
  (p : ProbabilityMeasure ((Z₁ × Z₂) × W) → (Z₁ × Z₂) × W → ℝ)
  (q : ProbabilityMeasure (Z₁ × Z₂) → Z₁ × Z₂ → ℝ)
  (coupling : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → Prop)
  (Phat : ProbabilityMeasure ((Z₁ × Z₂) × W)) (Qhat : ProbabilityMeasure (Z₁ × Z₂))
  (normG : SignedMeasure ((Z₁ × Z₂) × W) → ℝ≥0∞)
  (normK : SignedMeasure (Z₁ × Z₂) → ℝ≥0∞)
  (valueγ : Z₁ → (Z₂ × W → ℝ) → Z₂ → ℝ)
  (valueα : Z₁ → (Z₂ × W → ℝ) → (Z₂ → ℝ) → Z₂ → ℝ)
  (ξ : ℝ)
  (χ : ProbabilityMeasure ((Z₁ × Z₂) × W) → ProbabilityMeasure (Z₁ × Z₂) → ℝ)

/-- For [a raw direction](hyp:dc), [the direction is nuisance-preserving](goal): there is a
positive radius such that, for every time of absolute value at most that radius, the selected
regression of the law on the affine path equals the selected regression of the anchor almost
everywhere under the reference measure, and likewise for the selected auxiliary nuisance.
Source: Assumption `asmp:main`(4), definition of a nuisance-preserving direction. -/
def NuisancePreservingAt (dc : RawDirection (Z₁ × Z₂) W) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ c →
    (Definitions.selectedGamma valueγ
        (p (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1) t))
      =ᵐ[μ₁.prod μ₂] Definitions.selectedGamma valueγ (p Phat)) ∧
    (Definitions.selectedAlpha valueα
        (p (signedPathLaw Phat (((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1) t))
        (q (signedPathLaw Qhat ((μ₁.prod μ₂).withDensityᵥ dc.2) t))
      =ᵐ[μ₁.prod μ₂] Definitions.selectedAlpha valueα (p Phat) (q Qhat))

/-- [A finite feasible direction with nonzero first target derivative that is also
nuisance-preserving exists](goal), for [the model](hyp:modelSet). -/
def NuisancePreservingParametricDirection
    (modelSet : Set (ProbabilityMeasure ((Z₁ × Z₂) × W) × ProbabilityMeasure (Z₁ × Z₂))) : Prop :=
  ∃ dc : RawDirection (Z₁ × Z₂) W,
    Assumptions.ParametricDirectionAt μ₁ μ₂ μW modelSet Phat Qhat p q normG normK χ dc ∧
    NuisancePreservingAt μ₁ μ₂ μW p q Phat Qhat valueγ valueα dc

local notation "model" => feasibleModel μ₁ μ₂ μW M p q coupling
local notation "γ" => (fun P => Definitions.selectedGamma valueγ (p P))
local notation "α" => (fun P Q => Definitions.selectedAlpha valueα (p P) (q Q))

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option maxHeartbeats 8000000 in
/-- Given [the admissible anchor](hyp:h_anchor), [the direction norm laws](hyp:h_normG,h_normK),
[convex integrable slices and bounded anchor density](hyp:h_convex,h_density),
[one finite locally feasible nuisance-preserving direction with nonzero first target
derivative](hyp:h_parametric) and [an interior testing quantile](hyp:h_quantile),
[the norm-error fitted candidate classes have the eventual inverse-square-root sample-size
minimax lower rate for the explicit target χ, for every pair of radius sequences](goal).
No lower floor on the radii and no nuisance regularity is assumed. -/
lemma parametric_rootn_preserving_forχ
    (h_anchor : Assumptions.AdmissiblePresentation μ₁ μ₂ μW M model Phat Qhat (p Phat) (q Qhat))
    (h_normG : IsDirectionNorm ((μ₁.prod μ₂).prod μW) normG)
    (h_normK : IsDirectionNorm (μ₁.prod μ₂) normK)
    (h_convex : Assumptions.SliceClassConvex μ₂ μW M)
    (h_density : Assumptions.DensityBounded ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) Phat Qhat (p
      Phat) (q Qhat))
    (h_parametric : NuisancePreservingParametricDirection μ₁ μ₂ μW p q Phat Qhat normG
      normK valueγ valueα χ model)
    (h_quantile : 1 / 2 < ξ ∧ ξ < 1)
    : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤
          Definitions.CsMinimaxRisk χ N hN ξ
            ⟨lt_trans (by norm_num) h_quantile.1, h_quantile.2⟩
            (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N)) := by
  classical
  obtain ⟨dc,⟨hFinite,hJoint,hNonzero⟩,cInv,hcInv,hInv⟩ := h_parametric
  obtain ⟨b₀,b₁,hDensity⟩ := h_density
  have hb₀ : 0 < b₀ := hDensity.2.2.1
  have hpLower : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, b₀ ≤ p Phat x := hDensity.2.2.2.2.1.mono (fun _ hx => hx.1)
  have hqLower : ∀ᵐ z ∂μ₁.prod μ₂, b₀ ≤ q Qhat z := hDensity.2.2.2.2.2.mono (fun _ hz => hz.1)
  let G := ((μ₁.prod μ₂).prod μW).withDensityᵥ dc.1
  let H := (μ₁.prod μ₂).withDensityᵥ dc.2
  let n := rawDirectionNorm μ₁ μ₂ μW normG normK dc
  let B := n+1
  have hn : 0 ≤ n := ENNReal.toReal_nonneg
  have hBound := finite_norm_density_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK h_normG h_normK dc hFinite
  have hB : 0 < B := hBound.1
  have hgBound : eLpNorm dc.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := hBound.2.1
  have hkBound : eLpNorm dc.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := hBound.2.2
  obtain ⟨a,ha,hpMidAE,hqMidAE,hgcAE,hkcAE,hAdFamily⟩ := actual_convex_chord_path μ₁ μ₂ μW M h_convex.1 p q coupling Phat Qhat
    dc.1 dc.2 hFinite.1 hFinite.2.2.1 hFinite.2.1 hFinite.2.2.2.1 h_anchor hJoint
  let Pp := signedPathLaw Phat G a
  let Pm := signedPathLaw Phat G (-a)
  let Qp := signedPathLaw Qhat H a
  let Qm := signedPathLaw Qhat H (-a)
  let pMid := fun x => (p Pp x+p Pm x)/2
  let qMid := fun x => (q Qp x+q Qm x)/2
  let e : RawDirection (Z₁ × Z₂) W :=
    (fun x => (p Pp x-p Pm x)/(2*a),fun x => (q Qp x-q Qm x)/(2*a))
  have hpAE : pMid =ᵐ[((μ₁.prod μ₂).prod μW)] p Phat := hpMidAE
  have hqAE : qMid =ᵐ[μ₁.prod μ₂] q Qhat := hqMidAE
  have heG : e.1 =ᵐ[((μ₁.prod μ₂).prod μW)] dc.1 := hgcAE
  have heK : e.2 =ᵐ[μ₁.prod μ₂] dc.2 := hkcAE
  have haa : |a| ≤ a := by rw [abs_of_pos ha]
  have hma : |-a| ≤ a := by rw [abs_neg,abs_of_pos ha]
  have hSelPlus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pp Qp (hAdFamily a haa).1
  have hSelMinus := Case1FeasibilityComponents.feasibleModel_selected_admissible μ₁ μ₂ μW M p q coupling Pm Qm (hAdFamily (-a) hma).1
  have heMeasG : Measurable e.1 := (hSelPlus.2.1.1.sub hSelMinus.2.1.1).div_const (2*a)
  have heMeasK : Measurable e.2 := (hSelPlus.2.2.1.1.sub hSelMinus.2.2.1.1).div_const (2*a)
  have heFinite := finite_direction_congr_ae ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂) normG normK dc e hFinite heMeasG heMeasK heG heK
  have heNorm : rawDirectionNorm μ₁ μ₂ μW normG normK e=n := by
    unfold rawDirectionNorm
    rw [heFinite.2.1,heFinite.2.2]
    rfl
  have heGBound : eLpNorm e.1 ⊤ ((μ₁.prod μ₂).prod μW) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heG]
    exact hgBound
  have heKBound : eLpNorm e.2 ⊤ (μ₁.prod μ₂) ≤ ENNReal.ofReal B := by
    rw [eLpNorm_congr_ae heK]
    exact hkBound
  have heNormB : rawDirectionNorm μ₁ μ₂ μW normG normK e ≤ B := by rw [heNorm]; dsimp only [B]; linarith
  haveI hμFinite : IsFiniteMeasure ((μ₁.prod μ₂).prod μW) :=
    reference_finite_of_positive_density ((μ₁.prod μ₂).prod μW) Phat (p Phat) h_anchor.2.1 b₀ hb₀ hpLower
  haveI hνFinite : IsFiniteMeasure (μ₁.prod μ₂) :=
    reference_finite_of_positive_density (μ₁.prod μ₂) Qhat (q Qhat) h_anchor.2.2.1 b₀ hb₀ hqLower
  have hgSquare : Integrable (fun x => dc.1 x^2) ((μ₁.prod μ₂).prod μW) :=
    bounded_direction_square_integrable ((μ₁.prod μ₂).prod μW) dc.1 hFinite.1 (hgBound.trans_lt ENNReal.ofReal_lt_top)
  have hkSquare : Integrable (fun x => dc.2 x^2) (μ₁.prod μ₂) :=
    bounded_direction_square_integrable (μ₁.prod μ₂) dc.2 hFinite.2.2.1 (hkBound.trans_lt ENNReal.ofReal_lt_top)
  let CLC := (4/b₀)*((∫ x, dc.1 x^2 ∂(μ₁.prod μ₂).prod μW)+(∫ z, dc.2 z^2 ∂μ₁.prod μ₂))
  have hCLC : 0 ≤ CLC := mul_nonneg (div_nonneg (by norm_num) hb₀.le)
    (add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))
  let cap := min a (min cInv (min 1 (b₀/(2*(B+1)))))
  have hcap : 0 < cap := lt_min ha (lt_min hcInv (lt_min (by norm_num) (div_pos hb₀ (by positivity))))
  let δ := (2*ξ-1)^2/4
  have hδ : 0 < δ := (RateArithmeticComponents.testing_budget_range ξ h_quantile).1
  obtain ⟨c,hc,hcCap,hc1,hcBudget⟩ := positive_confidence_amplitude CLC δ cap hCLC hδ hcap
  let f := fun t => χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)
  have hfNonzero : deriv f 0 ≠ 0 := hNonzero
  obtain ⟨Nsep,hSep⟩ := rootn_target_separation f hfNonzero c hc
  let C := |deriv f 0| *c/2
  have hC : 0 < C := div_pos (mul_pos (abs_pos.mpr hfNonzero) hc) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro εγ εα
  refine ⟨Nsep,?_⟩
  intro N hNN hN
  have hSepN := hSep N hNN hN
  let t := c/Real.sqrt (N : ℝ) -- Held realization (not registered): t_N(the positive parametric step at positive sample size, proved by hAmp)
  have hAmp := rootn_confidence_budget N hN CLC c δ cap hc hcCap hcBudget
  have ht : 0 < t := hAmp.1
  have htCap : t ≤ cap := hAmp.2.1
  have htLimits : t ≤ a ∧ t ≤ cInv ∧ t ≤ 1 ∧ t ≤ b₀/(2*(B+1)) := by
    simpa only [cap,le_min_iff] using htCap
  have htHalf : t*B ≤ b₀/2 := by
    have hprod := (le_div_iff₀ (by positivity : 0 < 2*(B+1))).mp htLimits.2.2.2
    nlinarith
  have hFit (s : ℝ) (hs : |s|=t) :
      (signedPathLaw Phat G s,signedPathLaw Qhat H s) ∈ LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N) := by
    have hsa : |s| ≤ a := hs ▸ htLimits.1
    have hsInv : |s| ≤ cInv := hs ▸ htLimits.2.1
    have hAdm := hAdFamily s hsa
    have hRep := GeneralUpperBiasComponents.marginal_represents (μ₁.prod μ₂) μW (signedPathLaw Phat G s) _ hAdm.2.1
    have hAC : (trainingMarginal (signedPathLaw Phat G s) : Measure (Z₁ × Z₂)) ≪ μ₁.prod μ₂ := by
      rw [← hRep.2.2]
      exact withDensity_absolutelyContinuous _ _
    refine ⟨hAdm.1,?_,?_⟩
    · change eLpNorm (fun z => Definitions.selectedGamma valueγ (p Phat) z-
        Definitions.selectedGamma valueγ (p (signedPathLaw Phat G s)) z) 2
        (trainingMarginal (signedPathLaw Phat G s) : Measure (Z₁ × Z₂)) ≤ ((εγ N : ℝ≥0) : ℝ≥0∞)
      have heq : (fun z => Definitions.selectedGamma valueγ (p Phat) z-
          Definitions.selectedGamma valueγ (p (signedPathLaw Phat G s)) z)
          =ᵐ[(trainingMarginal (signedPathLaw Phat G s) : Measure (Z₁ × Z₂))] (fun _ => (0 : ℝ)) := by
        filter_upwards [(hInv s hsInv).1.filter_mono hAC.ae_le] with z hz
        rw [hz, sub_self]
      rw [eLpNorm_congr_ae heq]
      simp
    · change eLpNorm (fun z => Definitions.selectedAlpha valueα (p Phat) (q Qhat) z-
        Definitions.selectedAlpha valueα (p (signedPathLaw Phat G s)) (q (signedPathLaw Qhat H s)) z) 2
        (trainingMarginal (signedPathLaw Phat G s) : Measure (Z₁ × Z₂)) ≤ ((εα N : ℝ≥0) : ℝ≥0∞)
      have heq : (fun z => Definitions.selectedAlpha valueα (p Phat) (q Qhat) z-
          Definitions.selectedAlpha valueα (p (signedPathLaw Phat G s)) (q (signedPathLaw Qhat H s)) z)
          =ᵐ[(trainingMarginal (signedPathLaw Phat G s) : Measure (Z₁ × Z₂))] (fun _ => (0 : ℝ)) := by
        filter_upwards [(hInv s hsInv).2.filter_mono hAC.ae_le] with z hz
        rw [hz, sub_self]
      rw [eLpNorm_congr_ae heq]
      simp
  have hFitPlus := hFit t (abs_of_pos ht)
  have hFitMinus := hFit (-t) (by rw [abs_neg,abs_of_pos ht])
  have hOrigP (s : ℝ) (hs : |s| ≤ a) : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s)
      (Definitions.affineDensity (p Phat) dc.1 s) := by
    have hA := (hAdFamily s hs).2.1
    apply represents_density_congr_ae ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G s) _ _ hA
    · change Measurable (fun x => p Phat x+s*dc.1 x)
      exact h_anchor.2.1.1.add (measurable_const.mul hFinite.1)
    · filter_upwards [hpAE,heG] with x hx he
      change p Phat x+s*dc.1 x=pMid x+s*e.1 x
      rw [hx,he]
  have hOrigQ (s : ℝ) (hs : |s| ≤ a) : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H s)
      (Definitions.affineDensity (q Qhat) dc.2 s) := by
    have hA := (hAdFamily s hs).2.2.1
    apply represents_density_congr_ae (μ₁.prod μ₂) (signedPathLaw Qhat H s) _ _ hA
    · change Measurable (fun x => q Qhat x+s*dc.2 x)
      exact h_anchor.2.2.1.1.add (measurable_const.mul hFinite.2.2.1)
    · filter_upwards [hqAE,heK] with x hx he
      change q Qhat x+s*dc.2 x=qMid x+s*e.2 x
      rw [hx,he]
  have hPlusP := hOrigP t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hPlusQ := hOrigQ t (by rw [abs_of_pos ht]; exact htLimits.1)
  have hMinusP : RepresentsDensity ((μ₁.prod μ₂).prod μW) (signedPathLaw Phat G (-t)) (fun x => p Phat x-t*dc.1 x) := by
    have heq : Definitions.affineDensity (p Phat) dc.1 (-t)=(fun x => p Phat x-t*dc.1 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigP (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hMinusQ : RepresentsDensity (μ₁.prod μ₂) (signedPathLaw Qhat H (-t)) (fun x => q Qhat x-t*dc.2 x) := by
    have heq : Definitions.affineDensity (q Qhat) dc.2 (-t)=(fun x => q Qhat x-t*dc.2 x) := by
      funext x; dsimp only [Definitions.affineDensity]; ring
    rw [← heq]
    exact hOrigQ (-t) (by rw [abs_neg,abs_of_pos ht]; exact htLimits.1)
  have hpPositive : ∀ᵐ x ∂(μ₁.prod μ₂).prod μW, 0 < p Phat x+t*dc.1 x := by
    have hh := positive_two_sided_shift ((μ₁.prod μ₂).prod μW) (p Phat) dc.1 b₀ B t hB.le hpLower hgBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun x hx => lt_of_lt_of_le (by positivity : 0 < b₀/2) hx.1)
  have hqPositive : ∀ᵐ z ∂μ₁.prod μ₂, 0 < q Qhat z+t*dc.2 z := by
    have hh := positive_two_sided_shift (μ₁.prod μ₂) (q Qhat) dc.2 b₀ B t hB.le hqLower hkBound (by simpa only [abs_of_pos ht] using htHalf)
    exact hh.mono (fun z hz => lt_of_lt_of_le (by positivity : 0 < b₀/2) hz.1)
  have hH := two_sided_full_sample_hellinger_bound ((μ₁.prod μ₂).prod μW) (μ₁.prod μ₂)
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    (p Phat) dc.1 (q Qhat) dc.2 t b₀ hb₀ hpLower hqLower hPlusP hMinusP hPlusQ hMinusQ hpPositive hqPositive hgSquare hkSquare N
  have hHbudget : Causalean.Stat.Minimax.hellingerSqMeasure
      (jointSampleLaw (signedPathLaw Phat G t) (signedPathLaw Qhat H t) N)
      (jointSampleLaw (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t)) N) ≤ (2*ξ-1)^2/4 :=
    hH.trans hAmp.2.2
  have hTargetGap : 2*(C/Real.sqrt (N : ℝ)) ≤ |χ (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H (-t))-
      χ (signedPathLaw Phat G t) (signedPathLaw Qhat H t)| := by
    rw [abs_sub_comm]
    change 2*(C/Real.sqrt (N : ℝ)) ≤ |f t-f (-t)|
    have heq : 2*(C/Real.sqrt (N : ℝ))=|deriv f 0| *c/Real.sqrt (N : ℝ) := by dsimp only [C]; ring
    rw [heq]
    simpa only [neg_div] using hSepN
  exact cs_risk_ge_of_two_points χ N hN ξ h_quantile
    (LateOwnerSpaceCandidate.normFittedClass model γ α (γ Phat) (α Phat Qhat) (εγ N) (εα N))
    (signedPathLaw Phat G t) (signedPathLaw Phat G (-t)) (signedPathLaw Qhat H t) (signedPathLaw Qhat H (-t))
    hFitPlus hFitMinus (C/Real.sqrt (N : ℝ)) hTargetGap hHbudget


end Papers.GeneralFunctional.AEParametricRatePreserving
