import Mathlib

/-!
# Hausdorff's metric space hierarchy

Source: https://mathoverflow.net/questions/117893
Credit: @aysms

Question (as posed): for a metric space `M`, Hausdorff's `h(M)` is the metric space of the
nonempty closed bounded subsets of `M` with the Hausdorff metric. Set `H(0, M) = M` and
`H(n + 1, M) = h(H(n, M))`. If `M` is a finite-dimensional Euclidean space or Hilbert space, does
the process reach a fixed point: is there `k ≥ 0` with `H(k, M)` and `H(k + 1, M)` homeomorphic?

Conventions.
* `h(X)` is built for an extended metric space `X`: the closed sets of `X` carry the Hausdorff
  edistance (`TopologicalSpace.Closeds`), and `h(X)` is the subtype of the nonempty closed sets of
  finite diameter. On these the Hausdorff edistance is finite, so starting from a metric space
  every level is a genuine metric space, with Hausdorff's metric.
* Each level of the tower is bundled with its (extended) metric, `tower M n : Σ X, EMetricSpace X`;
  homeomorphic means for the topologies of these metrics.
* A finite-dimensional Euclidean space is `EuclideanSpace ℝ (Fin n)`; Hilbert space is the
  separable infinite-dimensional one, `ℓ²(ℕ)` (`lp (fun _ : ℕ => ℝ) 2`).
* The question is asked for both kinds of space; the statement records the affirmative answer for
  each, as the question is posed. The source's parenthetical "(or even isometric)" and its follow-up
  (whether the iteration can be continued into the transfinite when there is no fixed point) are
  not part of the statement.
-/

namespace OMA.S_mo_117893

/-- Hausdorff's `h(X)`: the nonempty closed bounded subsets of `X`. -/
def Hyp (X : Type) [EMetricSpace X] : Type :=
  {s : TopologicalSpace.Closeds X // (s : Set X).Nonempty ∧ Metric.ediam (s : Set X) ≠ ⊤}

/-- `h(X)` carries the Hausdorff (e)distance, restricted from the closed sets of `X`. -/
noncomputable instance instEMetricSpaceHyp (X : Type) [EMetricSpace X] : EMetricSpace (Hyp X) :=
  inferInstanceAs (EMetricSpace
    {s : TopologicalSpace.Closeds X // (s : Set X).Nonempty ∧ Metric.ediam (s : Set X) ≠ ⊤})

/-- The tower `H(n, M)`: `H(0, M) = M` and `H(n + 1, M) = h(H(n, M))`, each with its metric. -/
noncomputable def tower (M : Type) [EMetricSpace M] : ℕ → Σ X : Type, EMetricSpace X
  | 0 => ⟨M, inferInstance⟩
  | n + 1 => ⟨@Hyp (tower M n).1 (tower M n).2, @instEMetricSpaceHyp (tower M n).1 (tower M n).2⟩

/-- Two bundled (extended) metric spaces are homeomorphic. -/
def Homeomorphic (X Y : Σ X : Type, EMetricSpace X) : Prop :=
  letI := X.2
  letI := Y.2
  Nonempty (X.1 ≃ₜ Y.1)

theorem main :
    (∀ n : ℕ, ∃ k : ℕ, Homeomorphic (tower (EuclideanSpace ℝ (Fin n)) k)
      (tower (EuclideanSpace ℝ (Fin n)) (k + 1))) ∧
    ∃ k : ℕ, Homeomorphic (tower (lp (fun _ : ℕ => ℝ) 2) k)
      (tower (lp (fun _ : ℕ => ℝ) 2) (k + 1)) := by
  sorry

end OMA.S_mo_117893
