import Mathlib

/-!
# Bounded Diophantine sets

Source: https://mathoverflow.net/questions/391774
Credit: @aysms

A set `S ⊆ ℤ` is Diophantine if there is an integer polynomial `P(n, m̄)` with
`n ∈ S ↔ ∃ m̄ ∈ ℤ^k, P(n, m̄) = 0`. It is bounded Diophantine if moreover there is an integer
`N` such that for every `n ∈ ℤ` there are at most `N` vectors `m̄ ∈ ℤ^k` with `P(n, m̄) = 0`, and
uniquely Diophantine if for every `n` there is at most one such `m̄`. (Diophantine sets are exactly
the recursively enumerable ones.) The post asks what can be said about these classes, and in
particular: are the bounded Diophantine and the uniquely Diophantine sets the same class of sets,
and are the non-negative integers bounded Diophantine? Those two yes/no questions are stated here,
in the affirmative, as one conjunction.

Conventions. An integer polynomial in `n` and `m̄ = (m₁, …, m_k)` is an element of
`MvPolynomial (Option (Fin k)) ℤ`, the variable `none` standing for `n` and `some i` for `mᵢ`.
"At most `N` vectors" is `Set.encard ≤ N` (so infinitely many solutions are excluded), and
"at most one" is `Set.Subsingleton`. The number `k` of auxiliary variables is arbitrary.
-/

namespace OMA.S_mo_391774

/-- `P(n, m̄)`, evaluating `none ↦ n` and `some i ↦ m i`. -/
noncomputable def evalAt {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (n : ℤ) (m : Fin k → ℤ) :
    ℤ :=
  MvPolynomial.eval (fun o => Option.elim o n m) P

/-- The solutions `m̄ ∈ ℤ^k` of `P(n, m̄) = 0` for a given `n`. -/
def solutions {k : ℕ} (P : MvPolynomial (Option (Fin k)) ℤ) (n : ℤ) : Set (Fin k → ℤ) :=
  {m | evalAt P n m = 0}

/-- `S` is Diophantine: `n ∈ S ↔ ∃ m̄, P(n, m̄) = 0` for some integer polynomial `P`. -/
def IsDiophantine (S : Set ℤ) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Option (Fin k)) ℤ), ∀ n, n ∈ S ↔ (solutions P n).Nonempty

/-- `S` is bounded Diophantine: as above, with at most `N` solutions `m̄` for every `n`. -/
def IsBoundedDiophantine (S : Set ℤ) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Option (Fin k)) ℤ) (N : ℕ),
    (∀ n, (solutions P n).encard ≤ N) ∧ ∀ n, n ∈ S ↔ (solutions P n).Nonempty

/-- `S` is uniquely Diophantine: as above, with at most one solution `m̄` for every `n`. -/
def IsUniquelyDiophantine (S : Set ℤ) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Option (Fin k)) ℤ),
    (∀ n, (solutions P n).Subsingleton) ∧ ∀ n, n ∈ S ↔ (solutions P n).Nonempty

/-- The bounded Diophantine and the uniquely Diophantine sets are the same class, and the
non-negative integers are bounded Diophantine. -/
theorem main :
    (∀ S : Set ℤ, IsBoundedDiophantine S ↔ IsUniquelyDiophantine S) ∧
      IsBoundedDiophantine {n : ℤ | 0 ≤ n} := by
  sorry

end OMA.S_mo_391774
