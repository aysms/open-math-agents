import Mathlib

/-!
# Anti-flag transitive projective planes

Source: https://mathoverflow.net/questions/416881
Credit: @aysms

Question (as posed): let `Γ` be an axiomatic projective plane whose automorphism group acts
transitively on the anti-flags (the point-line pairs `(u, V)` with `u` not incident with `V`). In
the finite case, is `Γ` Desarguesian, that is, isomorphic to the plane `ℙ²(𝔽_q)` for some finite
field `𝔽_q`? (The source asks for a reference for this, which it believes to be well known; the
statement records the claim itself.)

Conventions.
* An axiomatic projective plane is Mathlib's `Configuration.ProjectivePlane P L`: points `P`,
  lines `L`, incidence `p ∈ l`. The finite case: `P` and `L` are finite.
* An automorphism is a pair of bijections `σ : P ≃ P`, `τ : L ≃ L` preserving incidence both
  ways. The automorphism group is transitive on anti-flags when any anti-flag can be carried to any
  other by an automorphism.
* `ℙ²(F)` has as points and as lines the one-dimensional subspaces of `F³`
  (`Projectivization F (Fin 3 → F)`), a point `[x]` lying on a line `[a]` when `a · x = 0`; this
  does not depend on the representatives (`Projectivization.rep`) chosen. Isomorphic means
  bijections on points and on lines that preserve incidence both ways.
-/

namespace OMA.S_mo_416881

/-- An automorphism of the incidence structure: bijections of points and of lines preserving
incidence both ways. -/
def IsAutomorphism {P L : Type} [Membership P L] (σ : P ≃ P) (τ : L ≃ L) : Prop :=
  ∀ (p : P) (l : L), p ∈ l ↔ σ p ∈ τ l

/-- The automorphism group acts transitively on the anti-flags. -/
def IsAntiFlagTransitive (P L : Type) [Membership P L] : Prop :=
  ∀ (u u' : P) (V V' : L), u ∉ V → u' ∉ V' →
    ∃ (σ : P ≃ P) (τ : L ≃ L), IsAutomorphism σ τ ∧ σ u = u' ∧ τ V = V'

/-- The plane is isomorphic to the Desarguesian plane `ℙ²(F)` over the field `F`. -/
def IsIsoToPG (P L : Type) [Membership P L] (F : Type) [Field F] : Prop :=
  ∃ (e : P ≃ Projectivization F (Fin 3 → F)) (f : L ≃ Projectivization F (Fin 3 → F)),
    ∀ (p : P) (l : L), p ∈ l ↔ (f l).rep ⬝ᵥ (e p).rep = 0

theorem main :
    ∀ (P L : Type) [Membership P L] [Finite P] [Finite L] [Configuration.ProjectivePlane P L],
      IsAntiFlagTransitive P L →
        ∃ (F : Type) (_ : Field F) (_ : Finite F), IsIsoToPG P L F := by
  sorry

end OMA.S_mo_416881
