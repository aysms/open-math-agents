import Mathlib

/-!
# A descending chain of fields from unit congruences

Source: https://mathoverflow.net/questions/472504
Credit: @aysms

Question (as posed): for an algebraic extension `K` of `ℚ` with ring of integers `𝒪_K`, let
`R_K = {x ∈ 𝒪_K : ∀ ε ∈ 𝒪_K^×, ∃ δ ∈ 𝒪_K^×, δ - 1 ≡ (ε - 1) x (mod (ε - 1)²)}`.
For a big field `K` (one whose degree `[K : ℚ]` is divisible by every prime power), let `K{1}` be
the field of fractions of `R_K` and `K{i + 1}` the field of fractions of `R_{K{i}}`; this gives a
descending chain `⋯ ⊆ K{i} ⊆ K{i - 1} ⊆ ⋯ ⊆ K{1} ⊆ K`. Question 2: does this sequence of fields
stabilize for all big fields `K`?

Conventions.
* Algebraic extensions of `ℚ` are the subfields of a fixed algebraic closure `ℚ̄`
  (`IntermediateField ℚ (AlgebraicClosure ℚ)`); every algebraic extension is isomorphic to one.
  For such a field `L`, `𝒪_L` is the set of elements of `L` integral over `ℤ`, and `𝒪_L^×` the
  set of `ε ∈ 𝒪_L` with `ε ≠ 0` and `ε⁻¹ ∈ 𝒪_L`.
* `a ≡ b (mod (ε - 1)²)` in `𝒪_L` means `a - b = (ε - 1)² y` for some `y ∈ 𝒪_L`.
* The field of fractions of `R_L ⊆ L` is the subfield of `L` it generates, `ℚ(R_L)`.
* The degree `[K : ℚ]` of an infinite algebraic extension is the supernatural number given by the
  least common multiple of the degrees of the finite subextensions (as in the source), so a prime
  power `p^k` divides it exactly when some finite subextension has degree divisible by `p^k`.
* `chain K 0 = K` and `chain K (i + 1)` is the field of fractions of `R_{chain K i}`, so
  `chain K i = K{i}` for `i ≥ 1`. Stabilizing means `chain K (i + 1) = chain K i` for some `i`.
* The statement records the affirmative answer to Question 2, as posed. Question 1 (for which big
  fields `K{1} = K`) is a separate, open-ended question and is not part of the statement.
-/

namespace OMA.S_mo_472504

/-- `x` lies in the ring of integers `𝒪_L` of `L`. -/
def InRingOfIntegers (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (x : AlgebraicClosure ℚ) :
    Prop :=
  x ∈ L ∧ IsIntegral ℤ x

/-- `ε` is a unit of `𝒪_L`. -/
def IsUnitOfIntegers (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (ε : AlgebraicClosure ℚ) :
    Prop :=
  InRingOfIntegers L ε ∧ ε ≠ 0 ∧ InRingOfIntegers L ε⁻¹

/-- The ring `R_L`. -/
def R (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Set (AlgebraicClosure ℚ) :=
  {x | InRingOfIntegers L x ∧ ∀ ε, IsUnitOfIntegers L ε → ∃ δ, IsUnitOfIntegers L δ ∧
    ∃ y, InRingOfIntegers L y ∧ (δ - 1) - (ε - 1) * x = (ε - 1) ^ 2 * y}

/-- `L` is big: every prime power divides `[L : ℚ]`. -/
def IsBig (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ p k : ℕ, p.Prime → ∃ M : IntermediateField ℚ (AlgebraicClosure ℚ),
    M ≤ L ∧ FiniteDimensional ℚ M ∧ p ^ k ∣ Module.finrank ℚ M

/-- The chain `K = K{0} ⊇ K{1} ⊇ K{2} ⊇ ⋯`, where `K{i + 1}` is the field of fractions of
`R_{K{i}}`. -/
noncomputable def chain (K : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)
  | 0 => K
  | i + 1 => IntermediateField.adjoin ℚ (R (chain K i))

theorem main :
    ∀ K : IntermediateField ℚ (AlgebraicClosure ℚ), IsBig K →
      ∃ i : ℕ, chain K (i + 1) = chain K i := by
  sorry

end OMA.S_mo_472504
