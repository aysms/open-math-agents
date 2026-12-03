import Mathlib

/-!
# Indecomposable "continua" (in the broad sense)

Source: https://mathoverflow.net/questions/37411
Credit: @aysms

Question (as posed): a "continuum" here is any infinite, complete, separable and connected metric
space, not necessarily compact. A "continuum" is "indecomposable" if it is not the union of two of
its proper infinite subsets, each of which is itself a "continuum". A compact indecomposable
continuum is known to have uncountably many proper infinite subsets that are themselves
"continua". If `C` is a non-compact "indecomposable continuum" and `S` is the set of all its proper
infinite subsets that are themselves "continua", what can be said about the cardinal number of `S`?

Conventions.
* A subset `A` of a metric space is a "continuum" when it is one with the restricted metric:
  infinite, complete (`IsComplete A`), separable (`TopologicalSpace.IsSeparable A`) and connected
  (`IsConnected A`).
* The source asks what can be said about `#S`, and gives as the point of comparison the known
  result for compact indecomposable continua: uncountably many such subsets. The statement records
  that the same holds without compactness, `S` is uncountable. (Since `C` is separable, `S`
  consists of closed sets of `C`, so `#S ≤ 2^ℵ₀` holds in any case.)
-/

namespace OMA.S_mo_37411

/-- `A` is a "continuum" in the broad sense: infinite, complete, separable and connected. -/
def IsContinuumSet {C : Type} [MetricSpace C] (A : Set C) : Prop :=
  A.Infinite ∧ IsComplete A ∧ TopologicalSpace.IsSeparable A ∧ IsConnected A

/-- `C` is indecomposable: it is not the union of two proper subsets that are "continua". -/
def IsIndecomposable (C : Type) [MetricSpace C] : Prop :=
  ¬ ∃ A B : Set C, A ≠ Set.univ ∧ B ≠ Set.univ ∧ A ∪ B = Set.univ ∧
    IsContinuumSet A ∧ IsContinuumSet B

theorem main :
    ∀ (C : Type) [MetricSpace C], IsContinuumSet (Set.univ : Set C) → ¬ CompactSpace C →
      IsIndecomposable C →
        ¬ {A : Set C | A ≠ Set.univ ∧ IsContinuumSet A}.Countable := by
  sorry

end OMA.S_mo_37411
