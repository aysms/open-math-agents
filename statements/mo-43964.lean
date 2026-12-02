import Mathlib

/-!
# Folner sequences of amenable groups of exponential growth

Source: https://mathoverflow.net/questions/43964
Credit: @aysms

Question (as posed): let `G` be an amenable group of exponential growth and `S` a finite
symmetric generating set; let `B_k` be the closed ball of radius `k` about the identity in the
Cayley graph and `b_k = |B_k|`. If `lim b_{k+1}/b_k` exists, then no subsequence of the `B_k` is
a Følner sequence for `G`. Is this also true for those amenable groups of exponential growth for
which `lim b_{k+1}/b_k` does not exist?

Conventions.
* The statement covers all amenable groups of exponential growth: the case where
  `lim b_{k+1}/b_k` exists is the one the source says is easy, so the claim for all such groups is
  equivalent to the question asked.
* `ball S k` is the set of products of at most `k` elements of `S` (the closed ball of radius `k`
  about `1` in the Cayley graph of `(G, S)`); it is finite since `S` is.
* A Følner sequence is a sequence of finite nonempty sets `F n` with
  `|g F_n Δ F_n| / |F_n| → 0` for every `g ∈ G` (left translates).
* `G` is finitely generated, hence countable, so amenability is equivalent to the existence of a
  Følner sequence (Følner's theorem); that is the definition used here.
* Exponential growth: `lim b_k^{1/k} > 1`. Since `b_{k+l} ≤ b_k b_l`, this limit equals
  `inf_k b_k^{1/k}`, so the condition is equivalent to `c^k ≤ b_k` for all `k`, for some `c > 1`.
* "A subsequence of the `B_k`" is `B_{φ n}` for a strictly increasing `φ : ℕ → ℕ`.
-/

namespace OMA.S_mo_43964

open Filter Topology

/-- The closed ball of radius `k` about `1` in the Cayley graph of `G` with respect to `S`:
products of at most `k` elements of `S`. -/
def ball {G : Type*} [Group G] (S : Set G) (k : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ k ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = g}

/-- `F` is a (left) Følner sequence: finite nonempty sets with `|g F_n Δ F_n| / |F_n| → 0`
for every `g`. -/
def IsFolnerSeq {G : Type*} [Group G] (F : ℕ → Set G) : Prop :=
  (∀ n, (F n).Finite ∧ (F n).Nonempty) ∧
    ∀ g : G, Tendsto (fun n => ((symmDiff ((g * ·) '' F n) (F n)).ncard : ℝ) / (F n).ncard) atTop (𝓝 0)

/-- A countable discrete group is amenable iff it has a Følner sequence. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ F : ℕ → Set G, IsFolnerSeq F

/-- Exponential growth with respect to `S`: `c ^ k ≤ |B_k|` for all `k`, for some `c > 1`. -/
def HasExponentialGrowth {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ k : ℕ, c ^ k ≤ ((ball S k).ncard : ℝ)

theorem main :
    ∀ (G : Type) [Group G] (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) →
      Subgroup.closure (S : Set G) = ⊤ → IsAmenable G → HasExponentialGrowth (S : Set G) →
        ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsFolnerSeq (fun n => ball (S : Set G) (φ n)) := by
  sorry

end OMA.S_mo_43964
