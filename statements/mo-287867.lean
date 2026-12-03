import Mathlib

/-!
# Variety of locally residually nilpotent groups

Source: https://mathoverflow.net/questions/287867
Credit: @aysms

Question (as posed): does there exist a variety of groups in which all finitely generated groups
are residually nilpotent, and which contains some finitely generated group that is not nilpotent?
That is, can a variety be locally residually nilpotent but not locally nilpotent?

Conventions.
* A variety of groups is the class of all groups satisfying a given set `W` of laws (Birkhoff).
  A law is a word in countably many variables, an element `w` of `FreeGroup ℕ`; a group `G`
  satisfies it when `w` evaluates to `1` under every assignment `f : ℕ → G` of the variables,
  that is `FreeGroup.lift f w = 1`.
* A group is residually nilpotent when the terms of its lower central series intersect in the
  trivial subgroup (equivalently, every nontrivial element survives in some nilpotent quotient).
* The groups are quantified in `Type`; every finitely generated group is isomorphic to one there.
* The statement records the affirmative answer, as the question is posed.
-/

namespace OMA.S_mo_287867

/-- `G` satisfies every law in `W`: it belongs to the variety of groups defined by `W`. -/
def SatisfiesLaws (W : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ W, ∀ f : ℕ → G, FreeGroup.lift f w = 1

/-- `G` is residually nilpotent: the lower central series of `G` intersects in `⊥`. -/
def IsResiduallyNilpotent (G : Type) [Group G] : Prop :=
  ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊥

theorem main :
    ∃ W : Set (FreeGroup ℕ),
      (∀ (G : Type) [Group G], Group.FG G → SatisfiesLaws W G → IsResiduallyNilpotent G) ∧
      ∃ (G : Type) (_ : Group G), Group.FG G ∧ SatisfiesLaws W G ∧ ¬ Group.IsNilpotent G := by
  sorry

end OMA.S_mo_287867
