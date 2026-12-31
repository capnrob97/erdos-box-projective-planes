import PlaneBox.Defs
import PlaneBox.BlockB
import PlaneBox.UpperA

/-! # Stage 1 — parts (c) `isGreatest_of_sets` and (d) `exact_31`. -/

namespace PlaneBox

open Finset

theorem isGreatest_of_sets {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1)
    (A B C : Finset (ZMod n))
    (hA : DistinctDiffs A) (hB : DistinctDiffs B) (hC : DistinctDiffs C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (cA : A.card = q + 1) (cB : B.card = q + 1) (cC : C.card = q + 1) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  have hb := exists_block A B C hA hB hC hAB hAC hBC
  rw [cA, cB, cC] at hb
  refine ⟨?_, ?_⟩
  · -- membership: the block from `exists_block` has exactly this size.
    have harith : n ^ 2 + n * ((q + 1) + (q + 1) + (q + 1)) =
        n ^ 2 + 3 * (n * (q + 1)) := by ring
    rwa [harith] at hb
  · -- upper bound: `card_le_plane` with a = 3, where 3.choose 2 = 3.
    intro x hx
    have hx' : ∃ S : Finset (Fin 3 × Fin n × Fin n), ¬ HasBox3 S ∧ S.card = x := hx
    obtain ⟨S, hSn, hSc⟩ := hx'
    have hle := card_le_plane hn S hSn
    rw [hSc] at hle
    have hch : (3 : ℕ).choose 2 = 3 := by decide
    rwa [hch] at hle

def A31 : Finset (ZMod 31) := {0, 1, 3, 8, 12, 18}
def B31 : Finset (ZMod 31) := {2, 4, 5, 10, 22, 26}
def C31 : Finset (ZMod 31) := {6, 7, 14, 17, 19, 23}

set_option maxRecDepth 4000 in
theorem exact_31 : IsGreatest (Sizes3 3 31 31) (31 ^ 2 + 3 * (31 * 6)) := by
  have hn : (31 : ℕ) = 5 ^ 2 + 5 + 1 := by decide
  have cA : A31.card = 5 + 1 := by decide
  have cB : B31.card = 5 + 1 := by decide
  have cC : C31.card = 5 + 1 := by decide
  have hA : DistinctDiffs A31 := by unfold DistinctDiffs; decide
  have hB : DistinctDiffs B31 := by unfold DistinctDiffs; decide
  have hC : DistinctDiffs C31 := by unfold DistinctDiffs; decide
  have hAB : Disjoint A31 B31 := by decide
  have hAC : Disjoint A31 C31 := by decide
  have hBC : Disjoint B31 C31 := by decide
  exact isGreatest_of_sets hn A31 B31 C31 hA hB hC hAB hAC hBC cA cB cC

end PlaneBox
