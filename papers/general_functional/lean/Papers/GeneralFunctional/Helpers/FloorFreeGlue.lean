module

public import Papers.GeneralFunctional.Helpers.Risk

/-!
# Removing the lower floor on the radii from a lower-rate statement

A risk bound proved for radius sequences that stay above `cmin / √N`, a root-`N` bound that holds
for all radius sequences, and (for the non-affine rate) a quadratic bound that holds for all
vanishing radius sequences, together give the full rate for all vanishing radius sequences.
The argument is elementary: the floor theorem is applied to the radii raised to the floor,
which agree with the given radii at every index where both are above the floor; at the other
indices the product term is at most `cmin / √N`.
-/

public section
set_option autoImplicit false
open Filter
open scoped ENNReal NNReal Topology

namespace Papers.GeneralFunctional.FloorFreeGlue

/-- For [a risk function of two radii and a positive sample size](hyp:R), [a positive floor
constant](hyp:cmin,hc), [a weight `k` equal to zero or one in applications](hyp:k,hk),
[the rate under the floor](hyp:hFloor), [a root-`N` rate for all radius sequences](hyp:hRoot) and
[a quadratic rate for all vanishing radius sequences](hyp:hQuad),
[the rate holds for all vanishing radius sequences](goal). -/
lemma floor_free_weighted
    (R : ℝ≥0 → ℝ≥0 → (N : ℕ) → 0 < N → ℝ≥0∞) (cmin k : ℝ) (hc : 0 < cmin) (hk : 0 ≤ k)
    (hFloor : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + k * (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN)
    (hRoot : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤ R (εγ N) (εα N) N hN)
    (hQuad : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * (k * (εγ N : ℝ) ^ 2)) ≤ R (εγ N) (εα N) N hN) :
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + k * (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN := by
  obtain ⟨C₁,hC₁,h₁⟩ := hFloor
  obtain ⟨C₂,hC₂,h₂⟩ := hRoot
  obtain ⟨C₃,hC₃,h₃⟩ := hQuad
  have hm : 0 < min C₂ C₃ := lt_min hC₂ hC₃
  have hKpos : 0 < 2 * (1 + cmin) := by positivity
  refine ⟨min C₁ (min C₂ C₃ / (2 * (1 + cmin))), lt_min hC₁ (div_pos hm hKpos), ?_⟩
  intro εγ εα hV
  let f : ℕ → ℝ≥0 := fun N => Real.toNNReal (cmin / Real.sqrt N)
  have hfnn (N : ℕ) : ((f N : ℝ≥0) : ℝ) = cmin / Real.sqrt N :=
    Real.coe_toNNReal _ (div_nonneg hc.le (Real.sqrt_nonneg _))
  let gγ : ℕ → ℝ≥0 := fun N => max (εγ N) (f N)
  let gα : ℕ → ℝ≥0 := fun N => max (εα N) (f N)
  have hgγ (N : ℕ) : ((gγ N : ℝ≥0) : ℝ) = max (εγ N : ℝ) (cmin / Real.sqrt N) := by
    rw [← hfnn N]; exact NNReal.coe_max _ _
  have hgα (N : ℕ) : ((gα N : ℝ≥0) : ℝ) = max (εα N : ℝ) (cmin / Real.sqrt N) := by
    rw [← hfnn N]; exact NNReal.coe_max _ _
  have hf : Tendsto (fun N : ℕ => cmin / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hVg : Assumptions.TolerancesVanish (fun N => (gγ N : ℝ)) (fun N => (gα N : ℝ)) := by
    constructor
    · have h := hV.1.max hf
      rw [max_self] at h
      exact h.congr fun N => (hgγ N).symm
    · have h := hV.2.max hf
      rw [max_self] at h
      exact h.congr fun N => (hgα N).symm
  have hFg : Assumptions.MainToleranceFloor cmin (fun N => (gγ N : ℝ)) (fun N => (gα N : ℝ)) := by
    refine ⟨hc, 0, fun N _ => ⟨?_, ?_⟩⟩
    · change cmin / Real.sqrt N ≤ ((gγ N : ℝ≥0) : ℝ)
      rw [hgγ N]; exact le_max_right _ _
    · change cmin / Real.sqrt N ≤ ((gα N : ℝ≥0) : ℝ)
      rw [hgα N]; exact le_max_right _ _
  obtain ⟨N₁,hN₁⟩ := h₁ gγ gα hVg hFg
  obtain ⟨N₂,hN₂⟩ := h₂ εγ εα
  obtain ⟨N₃,hN₃⟩ := h₃ εγ εα hV
  have hγ1 : ∀ᶠ N in atTop, (εγ N : ℝ) ≤ 1 := hV.1.eventually_le_const zero_lt_one
  have hα1 : ∀ᶠ N in atTop, (εα N : ℝ) ≤ 1 := hV.2.eventually_le_const zero_lt_one
  obtain ⟨N₄,hN₄⟩ := eventually_atTop.1 (hγ1.and hα1)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hNN hN
  have hNN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hNN)
  have hNN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hNN)
  have hNN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hNN)
  have hNN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hNN)
  obtain ⟨ha1,hb1⟩ := hN₄ N hNN4
  have hw0 : 0 ≤ (Real.sqrt N)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hfw : cmin / Real.sqrt N = cmin * (Real.sqrt N)⁻¹ := div_eq_mul_inv _ _
  have hR2 : ENNReal.ofReal (C₂ * (Real.sqrt N)⁻¹) ≤ R (εγ N) (εα N) N hN := by
    have h := hN₂ N hNN2 hN
    rwa [div_eq_mul_inv] at h
  have hR3 := hN₃ N hNN3 hN
  have ha0 : 0 ≤ (εγ N : ℝ) := NNReal.coe_nonneg _
  have hb0 : 0 ≤ (εα N : ℝ) := NNReal.coe_nonneg _
  have hrate0 : 0 ≤ (εγ N : ℝ) * (εα N : ℝ) + k * (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹ := by
    have := mul_nonneg ha0 hb0
    have := mul_nonneg hk (sq_nonneg (εγ N : ℝ))
    linarith
  by_cases hcase : cmin / Real.sqrt N ≤ (εγ N : ℝ) ∧ cmin / Real.sqrt N ≤ (εα N : ℝ)
  · have e1 : gγ N = εγ N := by
      apply NNReal.coe_injective
      rw [hgγ N]; exact max_eq_left hcase.1
    have e2 : gα N = εα N := by
      apply NNReal.coe_injective
      rw [hgα N]; exact max_eq_left hcase.2
    have h := hN₁ N hNN1 hN
    rw [e1, e2] at h
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hrate0)).trans h
  · have hprod : (εγ N : ℝ) * (εα N : ℝ) ≤ cmin * (Real.sqrt N)⁻¹ := by
      rw [← hfw]
      rcases not_and_or.1 hcase with h | h
      · have h' := (not_le.1 h).le
        calc (εγ N : ℝ) * (εα N : ℝ) ≤ (cmin / Real.sqrt N) * 1 :=
              mul_le_mul h' hb1 hb0 (div_nonneg hc.le (Real.sqrt_nonneg _))
          _ = cmin / Real.sqrt N := mul_one _
      · have h' := (not_le.1 h).le
        calc (εγ N : ℝ) * (εα N : ℝ) ≤ 1 * (cmin / Real.sqrt N) :=
              mul_le_mul ha1 h' hb0 zero_le_one
          _ = cmin / Real.sqrt N := one_mul _
    have hq0 : 0 ≤ k * (εγ N : ℝ) ^ 2 := mul_nonneg hk (sq_nonneg _)
    have s1 : min C₁ (min C₂ C₃ / (2 * (1 + cmin))) *
        ((εγ N : ℝ) * (εα N : ℝ) + k * (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹) ≤
        (min C₂ C₃ / (2 * (1 + cmin))) *
          ((1 + cmin) * (Real.sqrt N)⁻¹ + k * (εγ N : ℝ) ^ 2) := by
      apply mul_le_mul (min_le_right _ _) _ hrate0 (div_pos hm hKpos).le
      linarith
    have hK2 : min C₂ C₃ / (2 * (1 + cmin)) * (1 + cmin) = min C₂ C₃ / 2 := by
      have : (1 + cmin) ≠ 0 := by positivity
      field_simp
    have hK3 : min C₂ C₃ / (2 * (1 + cmin)) ≤ min C₂ C₃ / 2 :=
      div_le_div_of_nonneg_left hm.le (by norm_num) (by linarith)
    have s2 : (min C₂ C₃ / (2 * (1 + cmin))) *
          ((1 + cmin) * (Real.sqrt N)⁻¹ + k * (εγ N : ℝ) ^ 2) ≤
        (C₂ * (Real.sqrt N)⁻¹ + C₃ * (k * (εγ N : ℝ) ^ 2)) / 2 := by
      have e : (min C₂ C₃ / (2 * (1 + cmin))) *
          ((1 + cmin) * (Real.sqrt N)⁻¹ + k * (εγ N : ℝ) ^ 2) =
          min C₂ C₃ / 2 * (Real.sqrt N)⁻¹ +
            min C₂ C₃ / (2 * (1 + cmin)) * (k * (εγ N : ℝ) ^ 2) := by
        rw [mul_add, ← mul_assoc, hK2]
      rw [e]
      have t1 : min C₂ C₃ / 2 * (Real.sqrt N)⁻¹ ≤ C₂ / 2 * (Real.sqrt N)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left C₂ C₃]) hw0
      have t2 : min C₂ C₃ / (2 * (1 + cmin)) * (k * (εγ N : ℝ) ^ 2) ≤
          C₃ / 2 * (k * (εγ N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (hK3.trans (by linarith [min_le_right C₂ C₃])) hq0
      linarith
    have s3 : (C₂ * (Real.sqrt N)⁻¹ + C₃ * (k * (εγ N : ℝ) ^ 2)) / 2 ≤
        max (C₂ * (Real.sqrt N)⁻¹) (C₃ * (k * (εγ N : ℝ) ^ 2)) := by
      rcases le_total (C₂ * (Real.sqrt N)⁻¹) (C₃ * (k * (εγ N : ℝ) ^ 2)) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    refine (ENNReal.ofReal_le_ofReal (s1.trans (s2.trans s3))).trans ?_
    rw [ENNReal.ofReal_max]
    exact max_le hR2 hR3

/-- [The mixed-bias rate under the floor](hyp:hFloor) and [a root-`N` rate for all radius
sequences](hyp:hRoot) give [the mixed-bias rate for all vanishing radius sequences](goal). -/
lemma floor_free_mixed
    (R : ℝ≥0 → ℝ≥0 → (N : ℕ) → 0 < N → ℝ≥0∞) (cmin : ℝ) (hc : 0 < cmin)
    (hFloor : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainMixedBiasToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN)
    (hRoot : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤ R (εγ N) (εα N) N hN) :
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN := by
  have h := floor_free_weighted R cmin 0 hc le_rfl
    (by
      obtain ⟨C,hC,h⟩ := hFloor
      refine ⟨C,hC,fun εγ εα hV hF => ?_⟩
      obtain ⟨N₀,hN₀⟩ := h εγ εα hV hF
      exact ⟨N₀,fun N hNN hN => by simpa only [zero_mul, add_zero] using hN₀ N hNN hN⟩)
    hRoot
    ⟨1,one_pos,fun εγ εα _ => ⟨0,fun N _ hN => by
      simp only [zero_mul, mul_zero, ENNReal.ofReal_zero, zero_le]⟩⟩
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := h εγ εα hV
  exact ⟨N₀,fun N hNN hN => by simpa only [zero_mul, add_zero] using hN₀ N hNN hN⟩

/-- [The non-affine rate under the floor](hyp:hFloor), [a root-`N` rate for all radius
sequences](hyp:hRoot) and [a quadratic rate for all vanishing radius sequences](hyp:hQuad) give
[the non-affine rate for all vanishing radius sequences](goal). -/
lemma floor_free_general
    (R : ℝ≥0 → ℝ≥0 → (N : ℕ) → 0 < N → ℝ≥0∞) (cmin : ℝ) (hc : 0 < cmin)
    (hFloor : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      Assumptions.MainToleranceFloor cmin (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN)
    (hRoot : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C / Real.sqrt N) ≤ R (εγ N) (εα N) N hN)
    (hQuad : ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * (εγ N : ℝ) ^ 2) ≤ R (εγ N) (εα N) N hN) :
    ∃ C : ℝ, 0 < C ∧ ∀ εγ εα : ℕ → ℝ≥0,
      Assumptions.TolerancesVanish (fun N => (εγ N : ℝ)) (fun N => (εα N : ℝ)) →
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ hN : 0 < N,
        ENNReal.ofReal (C * ((εγ N : ℝ) * (εα N : ℝ) + (εγ N : ℝ) ^ 2 + (Real.sqrt N)⁻¹)) ≤
          R (εγ N) (εα N) N hN := by
  have h := floor_free_weighted R cmin 1 hc zero_le_one
    (by
      obtain ⟨C,hC,h⟩ := hFloor
      refine ⟨C,hC,fun εγ εα hV hF => ?_⟩
      obtain ⟨N₀,hN₀⟩ := h εγ εα hV hF
      exact ⟨N₀,fun N hNN hN => by simpa only [one_mul] using hN₀ N hNN hN⟩)
    hRoot
    (by
      obtain ⟨C,hC,h⟩ := hQuad
      refine ⟨C,hC,fun εγ εα hV => ?_⟩
      obtain ⟨N₀,hN₀⟩ := h εγ εα hV
      exact ⟨N₀,fun N hNN hN => by simpa only [one_mul] using hN₀ N hNN hN⟩)
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun εγ εα hV => ?_⟩
  obtain ⟨N₀,hN₀⟩ := h εγ εα hV
  exact ⟨N₀,fun N hNN hN => by simpa only [one_mul] using hN₀ N hNN hN⟩

end Papers.GeneralFunctional.FloorFreeGlue
