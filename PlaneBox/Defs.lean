import Mathlib

/-!
# Boxes in thin blocks on projective-plane sizes: definitions (FROZEN — do not edit)

Written by Claude for Rob Foster. The check files restate the results in these terms.
-/

namespace PlaneBox

/-- All 8 corners of a box are filled. The chosen coordinates need not be neighbours. -/
def HasBox3 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) : Prop :=
  ∃ x₁ x₂ y₁ y₂ z₁ z₂, x₁ < x₂ ∧ y₁ < y₂ ∧ z₁ < z₂ ∧
    (x₁, y₁, z₁) ∈ S ∧ (x₁, y₁, z₂) ∈ S ∧ (x₁, y₂, z₁) ∈ S ∧ (x₁, y₂, z₂) ∈ S ∧
    (x₂, y₁, z₁) ∈ S ∧ (x₂, y₁, z₂) ∈ S ∧ (x₂, y₂, z₁) ∈ S ∧ (x₂, y₂, z₂) ∈ S

/-- The possible numbers of filled cells of an `a × b × c` block with no filled box. -/
def Sizes3 (a b c : ℕ) : Set ℕ :=
  {n | ∃ S : Finset (Fin a × Fin b × Fin c), ¬ HasBox3 S ∧ S.card = n}

/-- Every nonzero difference of two members of `D` comes from one pair only. -/
def DistinctDiffs {n : ℕ} (D : Finset (ZMod n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a - b = c - d → a = b ∨ (a = c ∧ b = d)

end PlaneBox
