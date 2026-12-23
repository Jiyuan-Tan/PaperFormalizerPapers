module

public import Papers.GeneralFunctional.GeneralUpperBiasComponents

/-!
# The conditional-mean multiplier of a covariate-reweighting direction

For a target-law density `k` on a product space and a bounded integrand `F`, the conditional mean
of `F` given the first coordinate is `m(x) = ∫ F(x,d) k(x,d) dd / ∫ k(x,d) dd`.  If `m` is not
almost everywhere constant, the centred multiplier `ψ = m - E m` has mean zero under the target
law and the first-order change `∫ F ψ k` of the expectation of `F` equals the variance of `m`,
which is nonzero.
Source: `sections/main/examples.tex`, paragraph "Removing the lower floor".
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.ConditionalMeanMultiplier

variable {Z₁ Z₂ : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂]

/-- For [a reference measure on the second coordinate](hyp:μ₂), [a density](hyp:k), [an
integrand](hyp:F) and [a first coordinate](hyp:x), [the conditional mean is the fibre integral of
the integrand times the density divided by the fibre integral of the density](goal). -/
noncomputable def condMean (μ₂ : Measure Z₂) (k F : Z₁ × Z₂ → ℝ) (x : Z₁) : ℝ :=
  (∫ d, F (x,d) * k (x,d) ∂μ₂) / ∫ d, k (x,d) ∂μ₂

/-- For [bounded measurable functions](hyp:hg,hh,hgB,hhB), [the product integral of a function of
the first coordinate times a function of both is the integral of the first times the fibre
integral of the second](goal). -/
lemma integral_fst_mul (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (g : Z₁ → ℝ) (h : Z₁ × Z₂ → ℝ) (hg : Measurable g) (hh : Measurable h)
    (Cg Ch : ℝ) (hgB : ∀ x, |g x| ≤ Cg) (hhB : ∀ z, |h z| ≤ Ch) :
    (∫ z, g z.1 * h z ∂(μ₁.prod μ₂)) = ∫ x, g x * ∫ d, h (x,d) ∂μ₂ ∂μ₁ := by
  have hI : Integrable (fun z : Z₁ × Z₂ => g z.1 * h z) (μ₁.prod μ₂) :=
    Integrable.of_bound ((hg.comp measurable_fst).mul hh).aestronglyMeasurable (Cg*Ch)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hgB z.1) (hhB z) (abs_nonneg _) ((abs_nonneg _).trans (hgB z.1)))
  rw [integral_prod _ hI]
  exact integral_congr_ae (ae_of_all _ fun x => integral_const_mul (g x) fun d => h (x,d))

set_option maxHeartbeats 1600000 in
-- the proof carries several Fubini rewrites in one context
/-- For [a target law with a density between two positive constants](hyp:hq,ha,hkB) and
[a bounded measurable integrand](hyp:hF,hFB) on [a nonzero second reference](hyp:hμ₂), if
[the conditional mean of the integrand given the first coordinate is not almost everywhere
constant](hyp:hNonconst), then [the conditional mean minus its target-law mean is measurable,
bounded, has target-law mean zero, and the first-order change of the expectation of the integrand
along the reweighting by it is nonzero](goal). -/
lemma multiplier (μ₁ : Measure Z₁) (μ₂ : Measure Z₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (Q : ProbabilityMeasure (Z₁ × Z₂)) (k F : Z₁ × Z₂ → ℝ) (a b CF : ℝ)
    (hq : RepresentsDensity (μ₁.prod μ₂) Q k) (ha : 0 < a) (hkB : ∀ z, a ≤ k z ∧ k z ≤ b)
    (hF : Measurable F) (hFB : ∀ z, |F z| ≤ CF) (hμ₂ : μ₂ ≠ 0)
    (hNonconst : ¬ ∃ c : ℝ, ∀ᵐ x ∂μ₁, condMean μ₂ k F x = c) :
    let θ := ∫ z, condMean μ₂ k F z.1 ∂(Q : Measure (Z₁ × Z₂))
    let ψ := fun x => condMean μ₂ k F x - θ
    Measurable ψ ∧ (∀ x, |ψ x| ≤ |CF| + |θ|) ∧
      (∫ z, ψ z.1 ∂(Q : Measure (Z₁ × Z₂))) = 0 ∧
      (∫ z, F z * (ψ z.1 * k z) ∂(μ₁.prod μ₂)) ≠ 0 := by
  classical
  intro θ ψ
  let ν := μ₁.prod μ₂
  let m := condMean μ₂ k F
  let kX : Z₁ → ℝ := fun x => ∫ d, k (x,d) ∂μ₂
  let N : Z₁ → ℝ := fun x => ∫ d, F (x,d) * k (x,d) ∂μ₂
  have hk : Measurable k := hq.1
  have hk0 : ∀ z, 0 ≤ k z := fun z => ha.le.trans (hkB z).1
  have hkAbs : ∀ z, |k z| ≤ b := fun z => by rw [abs_of_nonneg (hk0 z)]; exact (hkB z).2
  have hFk : Measurable fun z => F z * k z := hF.mul hk
  have hFkAbs : ∀ z, |F z * k z| ≤ |CF| * b := fun z => by
    rw [abs_mul]
    exact mul_le_mul ((hFB z).trans (le_abs_self _)) (hkAbs z) (abs_nonneg _) (abs_nonneg _)
  have hkX : Measurable kX := hk.stronglyMeasurable.integral_prod_right'.measurable
  have hN : Measurable N := hFk.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable m := hN.div hkX
  have hu : 0 < μ₂.real univ := by
    unfold Measure.real
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ₂) (measure_ne_top _ _)
  have hkI : ∀ x, Integrable (fun d => k (x,d)) μ₂ := fun x =>
    Integrable.of_bound (hk.comp measurable_prodMk_left).aestronglyMeasurable b
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hkAbs (x,d))
  have hFkI : ∀ x, Integrable (fun d => F (x,d) * k (x,d)) μ₂ := fun x =>
    Integrable.of_bound (hFk.comp measurable_prodMk_left).aestronglyMeasurable (|CF| * b)
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hFkAbs (x,d))
  have hkXlow : ∀ x, μ₂.real univ * a ≤ kX x := by
    intro x
    have h1 : (∫ _d, a ∂μ₂) ≤ ∫ d, k (x,d) ∂μ₂ :=
      integral_mono (integrable_const a) (hkI x) (fun d => (hkB (x,d)).1)
    rwa [integral_const,smul_eq_mul] at h1
  have hkXup : ∀ x, kX x ≤ μ₂.real univ * b := by
    intro x
    have h1 : (∫ d, k (x,d) ∂μ₂) ≤ ∫ _d, b ∂μ₂ :=
      integral_mono (hkI x) (integrable_const b) (fun d => (hkB (x,d)).2)
    rwa [integral_const,smul_eq_mul] at h1
  have hkXpos : ∀ x, 0 < kX x := fun x => (mul_pos hu ha).trans_le (hkXlow x)
  have hkXAbs : ∀ x, |kX x| ≤ μ₂.real univ * b := fun x => by
    rw [abs_of_pos (hkXpos x)]; exact hkXup x
  have hNB : ∀ x, |N x| ≤ |CF| * kX x := by
    intro x
    calc |N x| ≤ ∫ d, |F (x,d) * k (x,d)| ∂μ₂ := abs_integral_le_integral_abs
      _ ≤ ∫ d, |CF| * k (x,d) ∂μ₂ := integral_mono (hFkI x).abs ((hkI x).const_mul _)
          (fun d => by
            change |F (x,d) * k (x,d)| ≤ |CF| * k (x,d)
            rw [abs_mul,abs_of_nonneg (hk0 (x,d))]
            exact mul_le_mul_of_nonneg_right ((hFB (x,d)).trans (le_abs_self _)) (hk0 (x,d)))
      _ = |CF| * kX x := integral_const_mul _ _
  have hmB : ∀ x, |m x| ≤ |CF| := by
    intro x
    change |N x / kX x| ≤ |CF|
    rw [abs_div,abs_of_pos (hkXpos x),div_le_iff₀ (hkXpos x)]
    exact hNB x
  have hNm : ∀ x, N x = m x * kX x := fun x => (div_mul_cancel₀ _ (hkXpos x).ne').symm
  have hψM : Measurable ψ := hm.sub measurable_const
  have hψB : ∀ x, |ψ x| ≤ |CF| + |θ| := fun x => (abs_sub _ _).trans (by linarith [hmB x])
  -- integrability on the first coordinate
  have hInt : ∀ g : Z₁ → ℝ, Measurable g → ∀ C : ℝ, (∀ x, |g x| ≤ C) →
      Integrable (fun x => g x * kX x) μ₁ := by
    intro g hg C hgC
    exact Integrable.of_bound (hg.mul hkX).aestronglyMeasurable (C * (μ₂.real univ * b))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hgC x) (hkXAbs x) (abs_nonneg _) ((abs_nonneg _).trans (hgC x)))
  have hOne : (∫ x, kX x ∂μ₁) = 1 := by
    have h1 := GeneralUpperBiasComponents.represented_integral ν Q k (fun _ => (1 : ℝ)) hq
    have h2 := integral_fst_mul μ₁ μ₂ (fun _ => (1 : ℝ)) k measurable_const hk 1 b
      (fun _ => by simp) hkAbs
    simp only [one_mul] at h1 h2
    rw [← h2,← h1]
    simp
  have hθ : θ = ∫ x, m x * kX x ∂μ₁ :=
    (GeneralUpperBiasComponents.represented_integral ν Q k (fun z => m z.1) hq).trans
      (integral_fst_mul μ₁ μ₂ m k hm hk |CF| b hmB hkAbs)
  have hψkX : (∫ x, ψ x * kX x ∂μ₁) = 0 := by
    have hfun : (fun x => ψ x * kX x) = fun x => m x * kX x - θ * kX x := by
      funext x
      change (m x - θ) * kX x = _
      ring
    have hkXI : Integrable kX μ₁ := by
      simpa only [one_mul] using hInt (fun _ => 1) measurable_const 1 (fun _ => by simp)
    rw [hfun,integral_sub (hInt m hm |CF| hmB) (hkXI.const_mul θ),integral_const_mul,hOne,← hθ]
    ring
  have hψ0 : (∫ z, ψ z.1 ∂(Q : Measure (Z₁ × Z₂))) = 0 := by
    rw [GeneralUpperBiasComponents.represented_integral ν Q k (fun z => ψ z.1) hq,
      integral_fst_mul μ₁ μ₂ ψ k hψM hk (|CF| + |θ|) b hψB hkAbs]
    exact hψkX
  refine ⟨hψM,hψB,hψ0,?_⟩
  have hsqI : Integrable (fun x => ψ x ^ 2 * kX x) μ₁ :=
    hInt (fun x => ψ x ^ 2) (hψM.pow_const 2) ((|CF| + |θ|)^2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψB x) 2)
  have hκ : (∫ z, F z * (ψ z.1 * k z) ∂ν) = ∫ x, ψ x ^ 2 * kX x ∂μ₁ := by
    have h1 : (∫ z, F z * (ψ z.1 * k z) ∂ν) = ∫ z, ψ z.1 * (F z * k z) ∂ν :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [h1,integral_fst_mul μ₁ μ₂ ψ (fun z => F z * k z) hψM hFk (|CF| + |θ|) (|CF| * b) hψB
      hFkAbs]
    have hfun : (fun x => ψ x * ∫ d, F (x,d) * k (x,d) ∂μ₂) =
        fun x => ψ x ^ 2 * kX x + θ * (ψ x * kX x) := by
      funext x
      change ψ x * N x = _
      rw [hNm x]
      change (m x - θ) * (m x * kX x) = (m x - θ)^2 * kX x + θ * ((m x - θ) * kX x)
      ring
    rw [hfun,integral_add hsqI ((hInt ψ hψM (|CF| + |θ|) hψB).const_mul θ),integral_const_mul,
      hψkX,mul_zero,add_zero]
  change (∫ z, F z * (ψ z.1 * k z) ∂ν) ≠ 0
  rw [hκ]
  intro hzero
  apply hNonconst
  refine ⟨θ,?_⟩
  have hnn : 0 ≤ᵐ[μ₁] fun x => ψ x ^ 2 * kX x :=
    ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hkXpos x).le
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsqI).mp hzero
  filter_upwards [hae] with x hx
  have hsq : ψ x ^ 2 = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact h
    · exact absurd h (hkXpos x).ne'
  have hψx : m x - θ = 0 := by simpa using hsq
  change m x = θ
  linarith

end Papers.GeneralFunctional.ConditionalMeanMultiplier
