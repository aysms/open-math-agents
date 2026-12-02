import OMAStatements.S_mo_394678

-- Problem: Verification of Improved constants in Brun-Titchmarsh theorem
-- Upstream: formal-conjectures statements/mo-394678.lean:0 (declaration OMA.S_mo_394678.main)
-- Credit: @aysms (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Since `1 < q < x`, both logarithms are positive and `log (x / q) = log x - log q > 0`; both
-- sides equal `2 x / (φ (log x - log q))`.
theorem OMA.solution : type_of% @OMA.S_mo_394678.main := by
  intro x q φ hq hqx hφ
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlt : Real.log q < Real.log x := Real.log_lt_log hq0 hqx
  have hdiv : Real.log (x / q) = Real.log x - Real.log q :=
    Real.log_div (ne_of_gt hx0) (ne_of_gt hq0)
  have hsub : Real.log x - Real.log q ≠ 0 := (sub_pos.2 hlt).ne'
  have hfrac : 1 - Real.log q / Real.log x = (Real.log x - Real.log q) / Real.log x := by
    field_simp
  rw [hdiv, hfrac]
  field_simp
