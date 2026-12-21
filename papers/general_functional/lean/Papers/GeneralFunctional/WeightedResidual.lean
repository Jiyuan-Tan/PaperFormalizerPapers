module

public import Papers.GeneralFunctional.ConditionalMeanMultiplier

/-!
# Residual of a weighted least-squares fit on a constant and one function

For a finite measure, a weight between two positive constants and two bounded functions `a`, `b`
such that `b` is not almost everywhere an affine function of `a`, the residual of the weighted
least-squares fit of `b` on the constant and `a` is orthogonal to both and not orthogonal to `b`.
Source: `sections/main/examples.tex`, treated-population example, last sentence.
-/

@[expose] public section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace Papers.GeneralFunctional.WeightedResidual

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 1600000 in
-- the proof expands several weighted integrals of products
/-- For [a finite measure](hyp:μ), [a measurable weight between two positive
constants](hyp:hlw,hw,hwB) and [two bounded measurable functions](hyp:ha,haB,hb,hbB), if [the
second is not almost everywhere an affine function of the first](hyp:hNon), then [some affine
combination has a residual whose weighted integrals against the constant and against the first
function vanish and whose weighted integral against the second does not](goal). -/
lemma weighted_residual (μ : Measure X) [IsFiniteMeasure μ] (w a b : X → ℝ) (lw uw Ca Cb : ℝ)
    (hlw : 0 < lw) (hw : Measurable w) (hwB : ∀ x, lw ≤ w x ∧ w x ≤ uw)
    (ha : Measurable a) (haB : ∀ x, |a x| ≤ Ca) (hb : Measurable b) (hbB : ∀ x, |b x| ≤ Cb)
    (hNon : ¬ ∃ c₀ c₁ : ℝ, ∀ᵐ x ∂μ, b x = c₀ + c₁ * a x) :
    ∃ c₀ c₁ : ℝ,
      (∫ x, (b x - c₀ - c₁ * a x) * w x ∂μ) = 0 ∧
      (∫ x, (b x - c₀ - c₁ * a x) * (a x * w x) ∂μ) = 0 ∧
      (∫ x, (b x - c₀ - c₁ * a x) * (b x * w x) ∂μ) ≠ 0 := by
  classical
  have hI : ∀ f : X → ℝ, Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → Integrable f μ :=
    fun f hf C hC => Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hProd : ∀ (f g : X → ℝ) (Cf Cg : ℝ), (∀ x, |f x| ≤ Cf) → (∀ x, |g x| ≤ Cg) →
      ∀ x, |f x * g x| ≤ |Cf| * |Cg| := fun f g Cf Cg hf hg x => by
    rw [abs_mul]
    exact mul_le_mul ((hf x).trans (le_abs_self _)) ((hg x).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  have hwAbs : ∀ x, |w x| ≤ uw := fun x => by
    rw [abs_of_nonneg (hlw.le.trans (hwB x).1)]
    exact (hwB x).2
  have hawB := hProd a w Ca uw haB hwAbs
  have hbwB := hProd b w Cb uw hbB hwAbs
  have h1 : Integrable w μ := hI w hw uw hwAbs
  have hfa : Integrable (fun x => a x * w x) μ := hI _ (ha.mul hw) _ hawB
  have hfb : Integrable (fun x => b x * w x) μ := hI _ (hb.mul hw) _ hbwB
  have hfaa : Integrable (fun x => a x * (a x * w x)) μ :=
    hI _ (ha.mul (ha.mul hw)) _ (hProd a _ Ca _ haB hawB)
  have hfab : Integrable (fun x => b x * (a x * w x)) μ :=
    hI _ (hb.mul (ha.mul hw)) _ (hProd b _ Cb _ hbB hawB)
  have hfbb : Integrable (fun x => b x * (b x * w x)) μ :=
    hI _ (hb.mul (hb.mul hw)) _ (hProd b _ Cb _ hbB hbwB)
  have hL : ∀ (f g h : X → ℝ) (c d : ℝ), Integrable f μ → Integrable g μ → Integrable h μ →
      Integrable (fun x => f x - c * g x - d * h x) μ ∧
      (∫ x, f x - c * g x - d * h x ∂μ) = (∫ x, f x ∂μ) - c * (∫ x, g x ∂μ) - d * ∫ x, h x ∂μ := by
    intro f g h c d hf hg hh
    have hfg : Integrable (fun x => f x - c * g x) μ := hf.sub (hg.const_mul c)
    have hdh : Integrable (fun x => d * h x) μ := hh.const_mul d
    refine ⟨hfg.sub hdh,?_⟩
    have hcg : Integrable (fun x => c * g x) μ := hg.const_mul c
    rw [integral_sub hfg hdh,integral_sub hf hcg,integral_const_mul,integral_const_mul]
  let m := ∫ x, w x ∂μ
  let A := ∫ x, a x * w x ∂μ
  let Bb := ∫ x, b x * w x ∂μ
  let A2 := ∫ x, a x * (a x * w x) ∂μ
  let AB := ∫ x, b x * (a x * w x) ∂μ
  have hE1 : ∀ c₀ c₁ : ℝ, (∫ x, (b x - c₀ - c₁ * a x) * w x ∂μ) = Bb - c₀ * m - c₁ * A := by
    intro c₀ c₁
    have hfun : (fun x => (b x - c₀ - c₁ * a x) * w x) =
        fun x => b x * w x - c₀ * w x - c₁ * (a x * w x) := by
      funext x
      ring
    rw [hfun]
    exact (hL _ _ _ c₀ c₁ hfb h1 hfa).2
  have hE2 : ∀ c₀ c₁ : ℝ, (∫ x, (b x - c₀ - c₁ * a x) * (a x * w x) ∂μ) =
      AB - c₀ * A - c₁ * A2 := by
    intro c₀ c₁
    have hfun : (fun x => (b x - c₀ - c₁ * a x) * (a x * w x)) =
        fun x => b x * (a x * w x) - c₀ * (a x * w x) - c₁ * (a x * (a x * w x)) := by
      funext x
      ring
    rw [hfun]
    exact (hL _ _ _ c₀ c₁ hfab hfa hfaa).2
  by_cases hμ0 : μ = 0
  · exfalso
    apply hNon
    refine ⟨0,0,?_⟩
    rw [hμ0]
    simp
  have hm : 0 < m := by
    have hpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ0) (measure_ne_top _ _)
    have hle : (∫ _x, lw ∂μ) ≤ m := integral_mono (integrable_const lw) h1 (fun x => (hwB x).1)
    rw [integral_const,smul_eq_mul] at hle
    exact (mul_pos hpos hlw).trans_le hle
  have hSolve : ∃ c₀ c₁ : ℝ, Bb - c₀ * m - c₁ * A = 0 ∧ AB - c₀ * A - c₁ * A2 = 0 := by
    by_cases hD : m * A2 - A * A = 0
    · obtain ⟨k,hkm⟩ : ∃ k : ℝ, k * m = A := ⟨A / m,div_mul_cancel₀ _ hm.ne'⟩
      obtain ⟨c,hc⟩ : ∃ c : ℝ, c * m = Bb := ⟨Bb / m,div_mul_cancel₀ _ hm.ne'⟩
      have hfun : (fun x => (a x - k) ^ 2 * w x) =
          fun x => a x * (a x * w x) - (2 * k) * (a x * w x) - (-k ^ 2) * w x := by
        funext x
        ring
      have hLk := hL _ _ _ (2 * k) (-k ^ 2) hfaa hfa h1
      have hsqI : Integrable (fun x => (a x - k) ^ 2 * w x) μ := by
        rw [hfun]
        exact hLk.1
      have hD' : m * A2 - (k * m) * (k * m) = 0 := by
        rw [hkm]
        exact hD
      have hsq : (∫ x, (a x - k) ^ 2 * w x ∂μ) = 0 := by
        rw [hfun,hLk.2]
        change A2 - 2 * k * A - (-k ^ 2) * m = 0
        apply mul_left_cancel₀ hm.ne'
        rw [← hkm]
        linear_combination hD'
      have hnn : 0 ≤ᵐ[μ] fun x => (a x - k) ^ 2 * w x :=
        ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hlw.le.trans (hwB x).1)
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsqI).mp hsq
      have haK : ∀ᵐ x ∂μ, a x = k := by
        filter_upwards [hae] with x hx
        have hwx : w x ≠ 0 := (hlw.trans_le (hwB x).1).ne'
        have h0 : (a x - k) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hx with h | h
          · exact h
          · exact absurd h hwx
        have h1' : a x - k = 0 := by simpa using h0
        linarith
      have hAB : AB = k * Bb := by
        change (∫ x, b x * (a x * w x) ∂μ) = k * ∫ x, b x * w x ∂μ
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [haK] with x hx
        rw [hx]
        ring
      refine ⟨c,0,?_,?_⟩
      · linear_combination -hc
      · rw [hAB,← hkm,← hc]
        ring
    · have hD' : m * A2 - A * A ≠ 0 := hD
      obtain ⟨c₀,h0⟩ : ∃ c₀ : ℝ, c₀ * (m * A2 - A * A) = A2 * Bb - A * AB :=
        ⟨_,div_mul_cancel₀ _ hD'⟩
      obtain ⟨c₁,h1'⟩ : ∃ c₁ : ℝ, c₁ * (m * A2 - A * A) = m * AB - A * Bb :=
        ⟨_,div_mul_cancel₀ _ hD'⟩
      refine ⟨c₀,c₁,?_,?_⟩
      · apply mul_left_cancel₀ hD'
        linear_combination (-m) * h0 + (-A) * h1'
      · apply mul_left_cancel₀ hD'
        linear_combination (-A) * h0 + (-A2) * h1'
  obtain ⟨c₀,c₁,hs1,hs2⟩ := hSolve
  refine ⟨c₀,c₁,by rw [hE1]; exact hs1,by rw [hE2]; exact hs2,?_⟩
  intro h3
  apply hNon
  refine ⟨c₀,c₁,?_⟩
  let ψ : X → ℝ := fun x => b x - c₀ - c₁ * a x
  have hψM : Measurable ψ := (hb.sub measurable_const).sub (ha.const_mul c₁)
  have hψB : ∀ x, |ψ x| ≤ |Cb| + |c₀| + |c₁| * |Ca| := by
    intro x
    have h := abs_sub (b x - c₀) (c₁ * a x)
    have h' := abs_sub (b x) c₀
    have h'' : |c₁ * a x| ≤ |c₁| * |Ca| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((haB x).trans (le_abs_self _)) (abs_nonneg _)
    change |b x - c₀ - c₁ * a x| ≤ _
    linarith [(hbB x).trans (le_abs_self Cb)]
  have hψw : Integrable (fun x => ψ x * w x) μ := hI _ (hψM.mul hw) _ (hProd ψ w _ uw hψB hwAbs)
  have hψa : Integrable (fun x => ψ x * (a x * w x)) μ :=
    hI _ (hψM.mul (ha.mul hw)) _ (hProd ψ _ _ _ hψB hawB)
  have hψb : Integrable (fun x => ψ x * (b x * w x)) μ :=
    hI _ (hψM.mul (hb.mul hw)) _ (hProd ψ _ _ _ hψB hbwB)
  have hψ1 : (∫ x, ψ x * w x ∂μ) = 0 := by
    change (∫ x, (b x - c₀ - c₁ * a x) * w x ∂μ) = 0
    rw [hE1]
    exact hs1
  have hψ2 : (∫ x, ψ x * (a x * w x) ∂μ) = 0 := by
    change (∫ x, (b x - c₀ - c₁ * a x) * (a x * w x) ∂μ) = 0
    rw [hE2]
    exact hs2
  have hfun : (fun x => ψ x ^ 2 * w x) =
      fun x => ψ x * (b x * w x) - c₀ * (ψ x * w x) - c₁ * (ψ x * (a x * w x)) := by
    funext x
    change (b x - c₀ - c₁ * a x) ^ 2 * w x = (b x - c₀ - c₁ * a x) * (b x * w x) -
      c₀ * ((b x - c₀ - c₁ * a x) * w x) - c₁ * ((b x - c₀ - c₁ * a x) * (a x * w x))
    ring
  have hLψ := hL _ _ _ c₀ c₁ hψb hψw hψa
  have hsqI : Integrable (fun x => ψ x ^ 2 * w x) μ := by
    rw [hfun]
    exact hLψ.1
  have hsq : (∫ x, ψ x ^ 2 * w x ∂μ) = 0 := by
    rw [hfun,hLψ.2,hψ1,hψ2]
    change (∫ x, (b x - c₀ - c₁ * a x) * (b x * w x) ∂μ) - c₀ * 0 - c₁ * 0 = 0
    rw [h3]
    ring
  have hnn : 0 ≤ᵐ[μ] fun x => ψ x ^ 2 * w x :=
    ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hlw.le.trans (hwB x).1)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hsqI).mp hsq
  filter_upwards [hae] with x hx
  have hwx : w x ≠ 0 := (hlw.trans_le (hwB x).1).ne'
  have h0 : ψ x ^ 2 = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · exact h
    · exact absurd h hwx
  have h1' : b x - c₀ - c₁ * a x = 0 := by simpa using h0
  linarith

end Papers.GeneralFunctional.WeightedResidual
