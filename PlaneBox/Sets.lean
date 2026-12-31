import PlaneBox.Defs

/-!
# Three disjoint sets for q = 7, 8 and 16

Proved by Bonnie, checked by Claude.
-/

namespace PlaneBox

def A57 : Finset (ZMod 57) := {0, 1, 3, 13, 32, 36, 43, 52}

def B57 : Finset (ZMod 57) := {2, 4, 8, 9, 17, 28, 31, 49}

def C57 : Finset (ZMod 57) := {6, 16, 18, 19, 24, 33, 40, 44}

theorem sets_57 : DistinctDiffs A57 ∧ DistinctDiffs B57 ∧ DistinctDiffs C57
    ∧ Disjoint A57 B57 ∧ Disjoint A57 C57 ∧ Disjoint B57 C57
    ∧ A57.card = 7 + 1 ∧ B57.card = 7 + 1 ∧ C57.card = 7 + 1 := by
  set_option maxRecDepth 8000 in

  have hA57 : DistinctDiffs A57 := by
    unfold DistinctDiffs
    decide

  have hB57 : DistinctDiffs B57 := by
    unfold DistinctDiffs
    decide

  have hC57 : DistinctDiffs C57 := by
    unfold DistinctDiffs
    decide

  have h_AB_disj : Disjoint A57 B57 := by decide
  have h_AC_disj : Disjoint A57 C57 := by decide
  have h_BC_disj : Disjoint B57 C57 := by decide

  have hA_card : A57.card = 7 + 1 := by decide
  have hB_card : B57.card = 7 + 1 := by decide
  have hC_card : C57.card = 7 + 1 := by decide

  exact ⟨hA57, hB57, hC57, h_AB_disj, h_AC_disj, h_BC_disj, hA_card, hB_card, hC_card⟩

def A73 : Finset (ZMod 73) := {0, 1, 3, 7, 15, 31, 36, 54, 63}

def B73 : Finset (ZMod 73) := {4, 6, 9, 13, 19, 27, 38, 39, 55}

def C73 : Finset (ZMod 73) := {8, 16, 20, 22, 23, 33, 42, 60, 65}

set_option maxRecDepth 50000
theorem sets_73_distinct_A : DistinctDiffs A73 := by
  unfold DistinctDiffs
  decide

theorem sets_73_distinct_B : DistinctDiffs B73 := by
  unfold DistinctDiffs
  decide

theorem sets_73_distinct_C : DistinctDiffs C73 := by
  unfold DistinctDiffs
  decide

theorem sets_73_disjoint_AB : Disjoint A73 B73 := by decide

theorem sets_73_disjoint_AC : Disjoint A73 C73 := by decide

theorem sets_73_disjoint_BC : Disjoint B73 C73 := by decide

theorem sets_73_card_A : A73.card = 8 + 1 := by decide

theorem sets_73_card_B : B73.card = 8 + 1 := by decide

theorem sets_73_card_C : C73.card = 8 + 1 := by decide

theorem sets_73 : DistinctDiffs A73 ∧ DistinctDiffs B73 ∧ DistinctDiffs C73
    ∧ Disjoint A73 B73 ∧ Disjoint A73 C73 ∧ Disjoint B73 C73
    ∧ A73.card = 8 + 1 ∧ B73.card = 8 + 1 ∧ C73.card = 8 + 1 := by
  exact ⟨sets_73_distinct_A, sets_73_distinct_B, sets_73_distinct_C,
         sets_73_disjoint_AB, sets_73_disjoint_AC, sets_73_disjoint_BC,
         sets_73_card_A, sets_73_card_B, sets_73_card_C⟩

/-- A quicker test: the differences of different members are all different. -/
theorem distinctDiffs_of_card {n : ℕ} (D : Finset (ZMod n))
    (h : (D.offDiag.image (fun p => p.1 - p.2)).card = D.offDiag.card) : DistinctDiffs D := by
  unfold DistinctDiffs
  intro a ha b hb c hc d hd eq
  by_cases hab : a = b
  · exact Or.inl hab
  · have hab_ne : a ≠ b := hab
    have h_ab_off : (a, b) ∈ D.offDiag := by
      rw [Finset.mem_offDiag]; exact ⟨ha, hb, hab_ne⟩
    by_cases hcd : c = d
    · have h0 : a - b = (0 : ZMod n) := by rw [eq, hcd]; simp
      have hab' : a = b := (sub_eq_zero.mp h0)
      contradiction
    · have hcd_ne : c ≠ d := hcd
      have h_cd_off : (c, d) ∈ D.offDiag := by
        rw [Finset.mem_offDiag]; exact ⟨hc, hd, hcd_ne⟩
      have h_inj : Set.InjOn (fun p : ZMod n × ZMod n => p.1 - p.2)
          (D.offDiag : Set (ZMod n × ZMod n)) := by
        rw [Finset.card_image_iff] at h
        exact h
      have h_eq : (a, b) = (c, d) := h_inj h_ab_off h_cd_off eq
      rw [Prod.ext_iff] at h_eq
      exact Or.inr h_eq

def A273 : Finset (ZMod 273) :=
  {23, 37, 46, 74, 91, 92, 95, 107, 117, 148, 155, 182, 184, 190, 195, 214, 234}

def B273 : Finset (ZMod 273) :=
  {48, 87, 100, 106, 110, 124, 140, 165, 191, 194, 196, 203, 211, 238, 239, 260, 271}

def C273 : Finset (ZMod 273) :=
  {10, 20, 25, 97, 115, 121, 143, 147, 164, 200, 209, 212, 223, 225, 256, 263, 264}

set_option maxRecDepth 500000 in
theorem a273_diffs :
    (A273.offDiag.image (fun p => p.1 - p.2)).card = A273.offDiag.card := by
  decide

set_option maxRecDepth 500000 in
theorem b273_diffs :
    (B273.offDiag.image (fun p => p.1 - p.2)).card = B273.offDiag.card := by
  decide

set_option maxRecDepth 500000 in
theorem c273_diffs :
    (C273.offDiag.image (fun p => p.1 - p.2)).card = C273.offDiag.card := by
  decide

set_option maxRecDepth 500000 in
theorem sets_273 : DistinctDiffs A273 ∧ DistinctDiffs B273 ∧ DistinctDiffs C273
    ∧ Disjoint A273 B273 ∧ Disjoint A273 C273 ∧ Disjoint B273 C273
    ∧ A273.card = 16 + 1 ∧ B273.card = 16 + 1 ∧ C273.card = 16 + 1 := by
  have hA := distinctDiffs_of_card A273 a273_diffs
  have hB := distinctDiffs_of_card B273 b273_diffs
  have hC := distinctDiffs_of_card C273 c273_diffs
  have h_AB_disj : Disjoint A273 B273 := by decide
  have h_AC_disj : Disjoint A273 C273 := by decide
  have h_BC_disj : Disjoint B273 C273 := by decide
  have hA_card : A273.card = 16 + 1 := by decide
  have hB_card : B273.card = 16 + 1 := by decide
  have hC_card : C273.card = 16 + 1 := by decide
  exact ⟨hA, hB, hC, h_AB_disj, h_AC_disj, h_BC_disj, hA_card, hB_card, hC_card⟩

end PlaneBox
