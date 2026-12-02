import OMAStatements.S_mo_344987

-- Problem: Two-variable singular perturbation analysis
-- Upstream: formal-conjectures statements/mo-344987.lean:0 (declaration OMA.S_mo_344987.main)
-- Credit: @aysms (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Part 1. The equation says `ε x + δ (x - 1) = -(ε δ x²)`. With `x₀ = δ / (ε + δ)` it gives
-- `x - x₀ = -(ε δ x²) / (ε + δ)`, and then
-- `x - (x₀ - ε δ x₀² / (ε + δ)) = -(ε δ / (ε + δ)) (x - x₀) (x + x₀)`; the bounds follow from
-- `x² ≤ M²`, `ε δ / (ε + δ) ≤ ε` and `|x + x₀| ≤ M + 1`.
-- Part 2. `f y = ε δ y² + ε y + δ (y - 1)` has `f 0 = -δ < 0 < ε δ + ε = f 1`, so it has a root
-- `x ∈ (0, 1)`; any root `y` satisfies `(y - x) (ε δ (y + x) + ε + δ) = 0`, so `y = x` or
-- `y = -(1/ε + 1/δ) - x < -(1/ε + 1/δ)`.

theorem OMA.solution : type_of% @OMA.S_mo_344987.main := by
  refine ⟨?_, ?_⟩
  · intro ε δ M x hε hδ hxM hx
    have hM : 0 ≤ M := le_trans (abs_nonneg x) hxM
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      have h1 : |x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hxM 2
      simpa [sq_abs] using h1
    have hs : 0 < ε + δ := by linarith
    have hεδ : 0 < ε * δ := mul_pos hε hδ
    have key : ε * x + δ * (x - 1) = -(ε * δ * x ^ 2) := by linarith
    -- the first bound
    have b1 : |ε * x + δ * (x - 1)| ≤ M ^ 2 * (ε * δ) := by
      rw [key, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    -- x - x₀ = -(ε δ x²) / (ε + δ)
    have e1 : x - δ / (ε + δ) = -(ε * δ * x ^ 2) / (ε + δ) := by
      field_simp
      linarith
    have hq : ε * δ / (ε + δ) ≤ ε := by
      rw [div_le_iff₀ hs]; nlinarith
    have b2 : |x - δ / (ε + δ)| ≤ M ^ 2 * ε := by
      rw [e1, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hs]
      rw [div_le_iff₀ hs]
      have h3 : ε * δ * x ^ 2 ≤ ε * δ * M ^ 2 := by nlinarith
      have h4 : 0 ≤ M ^ 2 * ε * ε := by positivity
      calc ε * δ * x ^ 2 ≤ ε * δ * M ^ 2 := h3
        _ ≤ M ^ 2 * ε * (ε + δ) := by nlinarith [h4]
    refine ⟨b1, b2, ?_⟩
    -- the second-order expansion
    set x₀ := δ / (ε + δ) with hx₀
    have hx₀0 : 0 ≤ x₀ := by positivity
    have hx₀1 : x₀ ≤ 1 := by rw [hx₀, div_le_one hs]; linarith
    have e2 : ε * δ ^ 3 / (ε + δ) ^ 3 = ε * δ / (ε + δ) * x₀ ^ 2 := by
      rw [hx₀]; field_simp
    have e3 : x - (x₀ - ε * δ ^ 3 / (ε + δ) ^ 3) =
        -(ε * δ / (ε + δ)) * ((x - x₀) * (x + x₀)) := by
      rw [e2]
      have h' : x - x₀ = -(ε * δ / (ε + δ)) * x ^ 2 := by rw [e1]; ring
      have : x = x₀ - ε * δ / (ε + δ) * x ^ 2 := by linarith
      nlinarith [this]
    rw [e3, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ ε * δ / (ε + δ))]
    have hsum : |x + x₀| ≤ M + 1 := by
      calc |x + x₀| ≤ |x| + |x₀| := abs_add_le _ _
        _ ≤ M + 1 := by rw [abs_of_nonneg hx₀0]; linarith
    have hdiff : |x - x₀| ≤ M ^ 2 * ε := b2
    have h1 : |x - x₀| * |x + x₀| ≤ (M ^ 2 * ε) * (M + 1) :=
      mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
    calc ε * δ / (ε + δ) * (|x - x₀| * |x + x₀|)
        ≤ ε * ((M ^ 2 * ε) * (M + 1)) :=
          mul_le_mul hq h1 (by positivity) (le_of_lt hε)
      _ = M ^ 2 * (M + 1) * ε ^ 2 := by ring
  · intro ε δ hε hδ
    set f : ℝ → ℝ := fun y => ε * δ * y ^ 2 + ε * y + δ * (y - 1) with hf
    have hcont : ContinuousOn f (Set.Icc 0 1) := by
      apply Continuous.continuousOn; rw [hf]; fun_prop
    have h0 : f 0 = -δ := by rw [hf]; ring
    have h1 : f 1 = ε * δ + ε := by rw [hf]; ring
    have hmem : (0 : ℝ) ∈ Set.Ioo (f 0) (f 1) := by
      rw [h0, h1]; constructor <;> nlinarith [mul_pos hε hδ]
    obtain ⟨x, ⟨hx0, hx1⟩, hfx⟩ := intermediate_value_Ioo (zero_le_one) hcont hmem
    refine ⟨x, hx0, hx1, hfx, ?_⟩
    intro y hy
    have hfac : (y - x) * (ε * δ * (y + x) + ε + δ) = 0 := by
      have hfx' : ε * δ * x ^ 2 + ε * x + δ * (x - 1) = 0 := hfx
      nlinarith [hfx', hy]
    rcases mul_eq_zero.1 hfac with h | h
    · left; linarith
    · right
      have hεδ : 0 < ε * δ := mul_pos hε hδ
      have hlt : ε * δ * y < -(ε + δ) := by nlinarith [mul_pos hεδ hx0]
      have hr : -(1 / ε + 1 / δ) = -(ε + δ) / (ε * δ) := by field_simp; ring
      rw [hr, lt_div_iff₀ hεδ]
      linarith
