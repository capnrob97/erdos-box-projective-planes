import PlaneBox.Defs

/-!
# Three disjoint tables for q = 3 and q = 4

The examples were found by Bonnie's own search; the lemmas about tables are by Floyd.
-/

namespace PlaneBox

/-- No two rows and two columns of the table `P` have all four crossings in `P`. -/
def RectFree {n : ℕ} (P : Finset (Fin n × Fin n)) : Prop :=
  ∀ x₁ x₂ y₁ y₂, x₁ < x₂ → y₁ < y₂ →
    ¬ ((x₁, y₁) ∈ P ∧ (x₁, y₂) ∈ P ∧ (x₂, y₁) ∈ P ∧ (x₂, y₂) ∈ P)

/-- The table with the given rows. -/
def table {n : ℕ} (row : Fin n → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.2 ∈ row p.1

theorem mem_table {n : ℕ} (row : Fin n → Finset (Fin n)) (p : Fin n × Fin n) : p ∈ table row ↔ p.2 ∈ row p.1 := by
  simp [table]

theorem table_rectFree {n : ℕ} (row : Fin n → Finset (Fin n))
    (h : ∀ x₁ x₂, x₁ < x₂ → (row x₁ ∩ row x₂).card ≤ 1) : RectFree (table row) := by
  intro x₁ x₂ y₁ y₂ hxy hyx h
  rcases h with ⟨hA, hB, hC, hD⟩
  have hA' : y₁ ∈ row x₁ := (mem_table row (x₁, y₁)).mp hA
  have hB' : y₂ ∈ row x₁ := (mem_table row (x₁, y₂)).mp hB
  have hC' : y₁ ∈ row x₂ := (mem_table row (x₂, y₁)).mp hC
  have hD' : y₂ ∈ row x₂ := (mem_table row (x₂, y₂)).mp hD
  have h1 : y₁ ∈ row x₁ ∩ row x₂ := Finset.mem_inter.mpr ⟨hA', hC'⟩
  have h2 : y₂ ∈ row x₁ ∩ row x₂ := Finset.mem_inter.mpr ⟨hB', hD'⟩
  exact Nat.not_le_of_lt (Finset.one_lt_card.mpr ⟨y₁, h1, y₂, h2, ne_of_lt hyx⟩) (h x₁ x₂ hxy)

theorem table_disjoint {n : ℕ} (R S : Fin n → Finset (Fin n)) (h : ∀ x, Disjoint (R x) (S x)) :
    Disjoint (table R) (table S) := by
  intro x hx₁ hx₂ p hp
  have hR : p ∈ table R := hx₁ hp
  have hS : p ∈ table S := hx₂ hp
  have hR' : p.2 ∈ R p.1 := (mem_table R p).mp hR
  have hS' : p.2 ∈ S p.1 := (mem_table S p).mp hS
  have hmem : p.2 ∈ R p.1 ∩ S p.1 := Finset.mem_inter.mpr ⟨hR', hS'⟩
  have hyl : R p.1 ∩ S p.1 ≤ R p.1 := fun z hz => (Finset.mem_inter.1 hz).1
  have hry : R p.1 ∩ S p.1 ≤ S p.1 := fun z hz => (Finset.mem_inter.1 hz).2
  -- goal is `p ∈ ∅` (pair), term is `p.2 ∈ ∅` (column); both reduce to `False`
  simpa using (h p.1) hyl hry hmem

theorem table_card {n k : ℕ} (row : Fin n → Finset (Fin n)) (h : ∀ x, (row x).card = k) :
    (table row).card = n * k := by
  unfold table
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp [h]

def r13A0 : Finset (Fin 13) := {(0: Fin 13), (1: Fin 13), (3: Fin 13), (9: Fin 13)}

def r13A1 : Finset (Fin 13) := {(1: Fin 13), (2: Fin 13), (4: Fin 13), (10: Fin 13)}

def r13A2 : Finset (Fin 13) := {(2: Fin 13), (3: Fin 13), (5: Fin 13), (11: Fin 13)}

def r13A3 : Finset (Fin 13) := {(3: Fin 13), (4: Fin 13), (6: Fin 13), (12: Fin 13)}

def r13A4 : Finset (Fin 13) := {(0: Fin 13), (4: Fin 13), (5: Fin 13), (7: Fin 13)}

def r13A5 : Finset (Fin 13) := {(1: Fin 13), (5: Fin 13), (6: Fin 13), (8: Fin 13)}

def r13A6 : Finset (Fin 13) := {(2: Fin 13), (6: Fin 13), (7: Fin 13), (9: Fin 13)}

def r13A7 : Finset (Fin 13) := {(3: Fin 13), (7: Fin 13), (8: Fin 13), (10: Fin 13)}

def r13A8 : Finset (Fin 13) := {(4: Fin 13), (8: Fin 13), (9: Fin 13), (11: Fin 13)}

def r13A9 : Finset (Fin 13) := {(5: Fin 13), (9: Fin 13), (10: Fin 13), (12: Fin 13)}

def r13A10 : Finset (Fin 13) := {(0: Fin 13), (6: Fin 13), (10: Fin 13), (11: Fin 13)}

def r13A11 : Finset (Fin 13) := {(1: Fin 13), (7: Fin 13), (11: Fin 13), (12: Fin 13)}

def r13A12 : Finset (Fin 13) := {(0: Fin 13), (2: Fin 13), (8: Fin 13), (12: Fin 13)}

def row13A (x : Fin 13) : Finset (Fin 13) := if (x.val = 12) then r13A12 else if (x.val = 11) then r13A11 else if (x.val = 10) then r13A10 else if (x.val = 9) then r13A9 else if (x.val = 8) then r13A8 else if (x.val = 7) then r13A7 else if (x.val = 6) then r13A6 else if (x.val = 5) then r13A5 else if (x.val = 4) then r13A4 else if (x.val = 3) then r13A3 else if (x.val = 2) then r13A2 else if (x.val = 1) then r13A1 else r13A0

def r13B0 : Finset (Fin 13) := {(2: Fin 13), (6: Fin 13), (7: Fin 13), (11: Fin 13)}

def r13B1 : Finset (Fin 13) := {(6: Fin 13), (8: Fin 13), (9: Fin 13), (12: Fin 13)}

def r13B2 : Finset (Fin 13) := {(0: Fin 13), (1: Fin 13), (4: Fin 13), (6: Fin 13)}

def r13B3 : Finset (Fin 13) := {(0: Fin 13), (7: Fin 13), (9: Fin 13), (10: Fin 13)}

def r13B4 : Finset (Fin 13) := {(1: Fin 13), (2: Fin 13), (3: Fin 13), (9: Fin 13)}

def r13B5 : Finset (Fin 13) := {(3: Fin 13), (4: Fin 13), (7: Fin 13), (12: Fin 13)}

def r13B6 : Finset (Fin 13) := {(1: Fin 13), (10: Fin 13), (11: Fin 13), (12: Fin 13)}

def r13B7 : Finset (Fin 13) := {(0: Fin 13), (2: Fin 13), (5: Fin 13), (12: Fin 13)}

def r13B8 : Finset (Fin 13) := {(3: Fin 13), (5: Fin 13), (6: Fin 13), (10: Fin 13)}

def r13B9 : Finset (Fin 13) := {(0: Fin 13), (3: Fin 13), (8: Fin 13), (11: Fin 13)}

def r13B10 : Finset (Fin 13) := {(1: Fin 13), (5: Fin 13), (7: Fin 13), (8: Fin 13)}

def r13B11 : Finset (Fin 13) := {(2: Fin 13), (4: Fin 13), (8: Fin 13), (10: Fin 13)}

def r13B12 : Finset (Fin 13) := {(4: Fin 13), (5: Fin 13), (9: Fin 13), (11: Fin 13)}

def row13B (x : Fin 13) : Finset (Fin 13) := if (x.val = 12) then r13B12 else if (x.val = 11) then r13B11 else if (x.val = 10) then r13B10 else if (x.val = 9) then r13B9 else if (x.val = 8) then r13B8 else if (x.val = 7) then r13B7 else if (x.val = 6) then r13B6 else if (x.val = 5) then r13B5 else if (x.val = 4) then r13B4 else if (x.val = 3) then r13B3 else if (x.val = 2) then r13B2 else if (x.val = 1) then r13B1 else r13B0

def r13C0 : Finset (Fin 13) := {(4: Fin 13), (5: Fin 13), (10: Fin 13), (12: Fin 13)}

def r13C1 : Finset (Fin 13) := {(3: Fin 13), (5: Fin 13), (7: Fin 13), (11: Fin 13)}

def r13C2 : Finset (Fin 13) := {(7: Fin 13), (8: Fin 13), (9: Fin 13), (10: Fin 13)}

def r13C3 : Finset (Fin 13) := {(1: Fin 13), (2: Fin 13), (5: Fin 13), (8: Fin 13)}

def r13C4 : Finset (Fin 13) := {(6: Fin 13), (8: Fin 13), (11: Fin 13), (12: Fin 13)}

def r13C5 : Finset (Fin 13) := {(0: Fin 13), (2: Fin 13), (10: Fin 13), (11: Fin 13)}

def r13C6 : Finset (Fin 13) := {(0: Fin 13), (3: Fin 13), (4: Fin 13), (8: Fin 13)}

def r13C7 : Finset (Fin 13) := {(1: Fin 13), (4: Fin 13), (9: Fin 13), (11: Fin 13)}

def r13C8 : Finset (Fin 13) := {(0: Fin 13), (1: Fin 13), (7: Fin 13), (12: Fin 13)}

def r13C9 : Finset (Fin 13) := {(2: Fin 13), (4: Fin 13), (6: Fin 13), (7: Fin 13)}

def r13C10 : Finset (Fin 13) := {(2: Fin 13), (3: Fin 13), (9: Fin 13), (12: Fin 13)}

def r13C11 : Finset (Fin 13) := {(0: Fin 13), (5: Fin 13), (6: Fin 13), (9: Fin 13)}

def r13C12 : Finset (Fin 13) := {(1: Fin 13), (3: Fin 13), (6: Fin 13), (10: Fin 13)}

def row13C (x : Fin 13) : Finset (Fin 13) := if (x.val = 12) then r13C12 else if (x.val = 11) then r13C11 else if (x.val = 10) then r13C10 else if (x.val = 9) then r13C9 else if (x.val = 8) then r13C8 else if (x.val = 7) then r13C7 else if (x.val = 6) then r13C6 else if (x.val = 5) then r13C5 else if (x.val = 4) then r13C4 else if (x.val = 3) then r13C3 else if (x.val = 2) then r13C2 else if (x.val = 1) then r13C1 else r13C0

theorem row13A_inter : ∀ x₁ x₂ : Fin 13, x₁ < x₂ → (row13A x₁ ∩ row13A x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13A_card : ∀ x : Fin 13, (row13A x).card = 4 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13B_inter : ∀ x₁ x₂ : Fin 13, x₁ < x₂ → (row13B x₁ ∩ row13B x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13B_card : ∀ x : Fin 13, (row13B x).card = 4 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13C_inter : ∀ x₁ x₂ : Fin 13, x₁ < x₂ → (row13C x₁ ∩ row13C x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13C_card : ∀ x : Fin 13, (row13C x).card = 4 := by
  set_option maxRecDepth 100000 in
  decide

theorem row13AB_disj : ∀ x : Fin 13, Disjoint (row13A x) (row13B x) := by
  set_option maxRecDepth 100000 in
  decide

theorem row13AC_disj : ∀ x : Fin 13, Disjoint (row13A x) (row13C x) := by
  set_option maxRecDepth 100000 in
  decide

theorem row13BC_disj : ∀ x : Fin 13, Disjoint (row13B x) (row13C x) := by
  set_option maxRecDepth 100000 in
  decide

theorem planes_13 : ∃ A B C : Finset (Fin 13 × Fin 13), RectFree A ∧ RectFree B ∧ RectFree C
    ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
    ∧ A.card = 13 * (3 + 1) ∧ B.card = 13 * (3 + 1) ∧ C.card = 13 * (3 + 1) := by
  have rectA := @table_rectFree 13 row13A (row13A_inter)
  have rectB := @table_rectFree 13 row13B (row13B_inter)
  have rectC := @table_rectFree 13 row13C (row13C_inter)
  have dAB := @table_disjoint 13 row13A row13B (row13AB_disj)
  have dAC := @table_disjoint 13 row13A row13C (row13AC_disj)
  have dBC := @table_disjoint 13 row13B row13C (row13BC_disj)
  have cA := @table_card 13 4 row13A (row13A_card)
  have cB := @table_card 13 4 row13B (row13B_card)
  have cC := @table_card 13 4 row13C (row13C_card)
  exact ⟨table row13A, table row13B, table row13C,
    rectA, rectB, rectC, dAB, dAC, dBC, cA, cB, cC⟩

def r21A0 : Finset (Fin 21) := {(0: Fin 21), (1: Fin 21), (4: Fin 21), (14: Fin 21), (16: Fin 21)}

def r21A1 : Finset (Fin 21) := {(1: Fin 21), (2: Fin 21), (5: Fin 21), (15: Fin 21), (17: Fin 21)}

def r21A2 : Finset (Fin 21) := {(2: Fin 21), (3: Fin 21), (6: Fin 21), (16: Fin 21), (18: Fin 21)}

def r21A3 : Finset (Fin 21) := {(3: Fin 21), (4: Fin 21), (7: Fin 21), (17: Fin 21), (19: Fin 21)}

def r21A4 : Finset (Fin 21) := {(4: Fin 21), (5: Fin 21), (8: Fin 21), (18: Fin 21), (20: Fin 21)}

def r21A5 : Finset (Fin 21) := {(0: Fin 21), (5: Fin 21), (6: Fin 21), (9: Fin 21), (19: Fin 21)}

def r21A6 : Finset (Fin 21) := {(1: Fin 21), (6: Fin 21), (7: Fin 21), (10: Fin 21), (20: Fin 21)}

def r21A7 : Finset (Fin 21) := {(0: Fin 21), (2: Fin 21), (7: Fin 21), (8: Fin 21), (11: Fin 21)}

def r21A8 : Finset (Fin 21) := {(1: Fin 21), (3: Fin 21), (8: Fin 21), (9: Fin 21), (12: Fin 21)}

def r21A9 : Finset (Fin 21) := {(2: Fin 21), (4: Fin 21), (9: Fin 21), (10: Fin 21), (13: Fin 21)}

def r21A10 : Finset (Fin 21) := {(3: Fin 21), (5: Fin 21), (10: Fin 21), (11: Fin 21), (14: Fin 21)}

def r21A11 : Finset (Fin 21) := {(4: Fin 21), (6: Fin 21), (11: Fin 21), (12: Fin 21), (15: Fin 21)}

def r21A12 : Finset (Fin 21) := {(5: Fin 21), (7: Fin 21), (12: Fin 21), (13: Fin 21), (16: Fin 21)}

def r21A13 : Finset (Fin 21) := {(6: Fin 21), (8: Fin 21), (13: Fin 21), (14: Fin 21), (17: Fin 21)}

def r21A14 : Finset (Fin 21) := {(7: Fin 21), (9: Fin 21), (14: Fin 21), (15: Fin 21), (18: Fin 21)}

def r21A15 : Finset (Fin 21) := {(8: Fin 21), (10: Fin 21), (15: Fin 21), (16: Fin 21), (19: Fin 21)}

def r21A16 : Finset (Fin 21) := {(9: Fin 21), (11: Fin 21), (16: Fin 21), (17: Fin 21), (20: Fin 21)}

def r21A17 : Finset (Fin 21) := {(0: Fin 21), (10: Fin 21), (12: Fin 21), (17: Fin 21), (18: Fin 21)}

def r21A18 : Finset (Fin 21) := {(1: Fin 21), (11: Fin 21), (13: Fin 21), (18: Fin 21), (19: Fin 21)}

def r21A19 : Finset (Fin 21) := {(2: Fin 21), (12: Fin 21), (14: Fin 21), (19: Fin 21), (20: Fin 21)}

def r21A20 : Finset (Fin 21) := {(0: Fin 21), (3: Fin 21), (13: Fin 21), (15: Fin 21), (20: Fin 21)}

def row21A (x : Fin 21) : Finset (Fin 21) := if (x.val = 20) then r21A20 else if (x.val = 19) then r21A19 else if (x.val = 18) then r21A18 else if (x.val = 17) then r21A17 else if (x.val = 16) then r21A16 else if (x.val = 15) then r21A15 else if (x.val = 14) then r21A14 else if (x.val = 13) then r21A13 else if (x.val = 12) then r21A12 else if (x.val = 11) then r21A11 else if (x.val = 10) then r21A10 else if (x.val = 9) then r21A9 else if (x.val = 8) then r21A8 else if (x.val = 7) then r21A7 else if (x.val = 6) then r21A6 else if (x.val = 5) then r21A5 else if (x.val = 4) then r21A4 else if (x.val = 3) then r21A3 else if (x.val = 2) then r21A2 else if (x.val = 1) then r21A1 else r21A0

def r21B0 : Finset (Fin 21) := {(6: Fin 21), (7: Fin 21), (8: Fin 21), (12: Fin 21), (18: Fin 21)}

def r21B1 : Finset (Fin 21) := {(0: Fin 21), (8: Fin 21), (10: Fin 21), (11: Fin 21), (16: Fin 21)}

def r21B2 : Finset (Fin 21) := {(5: Fin 21), (8: Fin 21), (13: Fin 21), (17: Fin 21), (20: Fin 21)}

def r21B3 : Finset (Fin 21) := {(2: Fin 21), (8: Fin 21), (9: Fin 21), (14: Fin 21), (15: Fin 21)}

def r21B4 : Finset (Fin 21) := {(6: Fin 21), (11: Fin 21), (15: Fin 21), (17: Fin 21), (19: Fin 21)}

def r21B5 : Finset (Fin 21) := {(1: Fin 21), (7: Fin 21), (13: Fin 21), (15: Fin 21), (16: Fin 21)}

def r21B6 : Finset (Fin 21) := {(3: Fin 21), (9: Fin 21), (11: Fin 21), (13: Fin 21), (18: Fin 21)}

def r21B7 : Finset (Fin 21) := {(4: Fin 21), (6: Fin 21), (10: Fin 21), (13: Fin 21), (14: Fin 21)}

def r21B8 : Finset (Fin 21) := {(2: Fin 21), (4: Fin 21), (5: Fin 21), (7: Fin 21), (11: Fin 21)}

def r21B9 : Finset (Fin 21) := {(5: Fin 21), (14: Fin 21), (16: Fin 21), (18: Fin 21), (19: Fin 21)}

def r21B10 : Finset (Fin 21) := {(0: Fin 21), (4: Fin 21), (15: Fin 21), (18: Fin 21), (20: Fin 21)}

def r21B11 : Finset (Fin 21) := {(0: Fin 21), (3: Fin 21), (7: Fin 21), (14: Fin 21), (17: Fin 21)}

def r21B12 : Finset (Fin 21) := {(1: Fin 21), (2: Fin 21), (10: Fin 21), (17: Fin 21), (18: Fin 21)}

def r21B13 : Finset (Fin 21) := {(7: Fin 21), (9: Fin 21), (10: Fin 21), (19: Fin 21), (20: Fin 21)}

def r21B14 : Finset (Fin 21) := {(0: Fin 21), (2: Fin 21), (12: Fin 21), (13: Fin 21), (19: Fin 21)}

def r21B15 : Finset (Fin 21) := {(1: Fin 21), (11: Fin 21), (12: Fin 21), (14: Fin 21), (20: Fin 21)}

def r21B16 : Finset (Fin 21) := {(1: Fin 21), (3: Fin 21), (4: Fin 21), (8: Fin 21), (19: Fin 21)}

def r21B17 : Finset (Fin 21) := {(2: Fin 21), (3: Fin 21), (6: Fin 21), (16: Fin 21), (20: Fin 21)}

def r21B18 : Finset (Fin 21) := {(3: Fin 21), (5: Fin 21), (10: Fin 21), (12: Fin 21), (15: Fin 21)}

def r21B19 : Finset (Fin 21) := {(0: Fin 21), (1: Fin 21), (5: Fin 21), (6: Fin 21), (9: Fin 21)}

def r21B20 : Finset (Fin 21) := {(4: Fin 21), (9: Fin 21), (12: Fin 21), (16: Fin 21), (17: Fin 21)}

def row21B (x : Fin 21) : Finset (Fin 21) := if (x.val = 20) then r21B20 else if (x.val = 19) then r21B19 else if (x.val = 18) then r21B18 else if (x.val = 17) then r21B17 else if (x.val = 16) then r21B16 else if (x.val = 15) then r21B15 else if (x.val = 14) then r21B14 else if (x.val = 13) then r21B13 else if (x.val = 12) then r21B12 else if (x.val = 11) then r21B11 else if (x.val = 10) then r21B10 else if (x.val = 9) then r21B9 else if (x.val = 8) then r21B8 else if (x.val = 7) then r21B7 else if (x.val = 6) then r21B6 else if (x.val = 5) then r21B5 else if (x.val = 4) then r21B4 else if (x.val = 3) then r21B3 else if (x.val = 2) then r21B2 else if (x.val = 1) then r21B1 else r21B0

def r21C0 : Finset (Fin 21) := {(2: Fin 21), (5: Fin 21), (9: Fin 21), (15: Fin 21), (17: Fin 21)}

def r21C1 : Finset (Fin 21) := {(4: Fin 21), (9: Fin 21), (14: Fin 21), (18: Fin 21), (20: Fin 21)}

def r21C2 : Finset (Fin 21) := {(1: Fin 21), (4: Fin 21), (10: Fin 21), (11: Fin 21), (15: Fin 21)}

def r21C3 : Finset (Fin 21) := {(5: Fin 21), (11: Fin 21), (12: Fin 21), (16: Fin 21), (20: Fin 21)}

def r21C4 : Finset (Fin 21) := {(3: Fin 21), (7: Fin 21), (9: Fin 21), (10: Fin 21), (12: Fin 21)}

def r21C5 : Finset (Fin 21) := {(2: Fin 21), (3: Fin 21), (8: Fin 21), (11: Fin 21), (14: Fin 21)}

def r21C6 : Finset (Fin 21) := {(4: Fin 21), (8: Fin 21), (12: Fin 21), (17: Fin 21), (19: Fin 21)}

def r21C7 : Finset (Fin 21) := {(3: Fin 21), (15: Fin 21), (16: Fin 21), (18: Fin 21), (19: Fin 21)}

def r21C8 : Finset (Fin 21) := {(0: Fin 21), (10: Fin 21), (14: Fin 21), (16: Fin 21), (17: Fin 21)}

def r21C9 : Finset (Fin 21) := {(0: Fin 21), (7: Fin 21), (8: Fin 21), (15: Fin 21), (20: Fin 21)}

def r21C10 : Finset (Fin 21) := {(1: Fin 21), (8: Fin 21), (9: Fin 21), (13: Fin 21), (16: Fin 21)}

def r21C11 : Finset (Fin 21) := {(2: Fin 21), (10: Fin 21), (13: Fin 21), (19: Fin 21), (20: Fin 21)}

def r21C12 : Finset (Fin 21) := {(0: Fin 21), (6: Fin 21), (9: Fin 21), (11: Fin 21), (19: Fin 21)}

def r21C13 : Finset (Fin 21) := {(0: Fin 21), (1: Fin 21), (2: Fin 21), (12: Fin 21), (18: Fin 21)}

def r21C14 : Finset (Fin 21) := {(1: Fin 21), (3: Fin 21), (6: Fin 21), (17: Fin 21), (20: Fin 21)}

def r21C15 : Finset (Fin 21) := {(0: Fin 21), (3: Fin 21), (4: Fin 21), (5: Fin 21), (13: Fin 21)}

def r21C16 : Finset (Fin 21) := {(6: Fin 21), (12: Fin 21), (13: Fin 21), (14: Fin 21), (15: Fin 21)}

def r21C17 : Finset (Fin 21) := {(1: Fin 21), (5: Fin 21), (7: Fin 21), (14: Fin 21), (19: Fin 21)}

def r21C18 : Finset (Fin 21) := {(2: Fin 21), (4: Fin 21), (6: Fin 21), (7: Fin 21), (16: Fin 21)}

def r21C19 : Finset (Fin 21) := {(7: Fin 21), (11: Fin 21), (13: Fin 21), (17: Fin 21), (18: Fin 21)}

def r21C20 : Finset (Fin 21) := {(5: Fin 21), (6: Fin 21), (8: Fin 21), (10: Fin 21), (18: Fin 21)}

def row21C (x : Fin 21) : Finset (Fin 21) := if (x.val = 20) then r21C20 else if (x.val = 19) then r21C19 else if (x.val = 18) then r21C18 else if (x.val = 17) then r21C17 else if (x.val = 16) then r21C16 else if (x.val = 15) then r21C15 else if (x.val = 14) then r21C14 else if (x.val = 13) then r21C13 else if (x.val = 12) then r21C12 else if (x.val = 11) then r21C11 else if (x.val = 10) then r21C10 else if (x.val = 9) then r21C9 else if (x.val = 8) then r21C8 else if (x.val = 7) then r21C7 else if (x.val = 6) then r21C6 else if (x.val = 5) then r21C5 else if (x.val = 4) then r21C4 else if (x.val = 3) then r21C3 else if (x.val = 2) then r21C2 else if (x.val = 1) then r21C1 else r21C0

theorem row21A_inter : ∀ x₁ x₂ : Fin 21, x₁ < x₂ → (row21A x₁ ∩ row21A x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21A_card : ∀ x : Fin 21, (row21A x).card = 5 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21B_inter : ∀ x₁ x₂ : Fin 21, x₁ < x₂ → (row21B x₁ ∩ row21B x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21B_card : ∀ x : Fin 21, (row21B x).card = 5 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21C_inter : ∀ x₁ x₂ : Fin 21, x₁ < x₂ → (row21C x₁ ∩ row21C x₂).card ≤ 1 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21C_card : ∀ x : Fin 21, (row21C x).card = 5 := by
  set_option maxRecDepth 100000 in
  decide

theorem row21AB_disj : ∀ x : Fin 21, Disjoint (row21A x) (row21B x) := by
  set_option maxRecDepth 100000 in
  decide

theorem row21AC_disj : ∀ x : Fin 21, Disjoint (row21A x) (row21C x) := by
  set_option maxRecDepth 100000 in
  decide

theorem row21BC_disj : ∀ x : Fin 21, Disjoint (row21B x) (row21C x) := by
  set_option maxRecDepth 100000 in
  decide

theorem planes_21 : ∃ A B C : Finset (Fin 21 × Fin 21), RectFree A ∧ RectFree B ∧ RectFree C
    ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C
    ∧ A.card = 21 * (4 + 1) ∧ B.card = 21 * (4 + 1) ∧ C.card = 21 * (4 + 1) := by
  have rectA := @table_rectFree 21 row21A (row21A_inter)
  have rectB := @table_rectFree 21 row21B (row21B_inter)
  have rectC := @table_rectFree 21 row21C (row21C_inter)
  have dAB := @table_disjoint 21 row21A row21B (row21AB_disj)
  have dAC := @table_disjoint 21 row21A row21C (row21AC_disj)
  have dBC := @table_disjoint 21 row21B row21C (row21BC_disj)
  have cA := @table_card 21 5 row21A (row21A_card)
  have cB := @table_card 21 5 row21B (row21B_card)
  have cC := @table_card 21 5 row21C (row21C_card)
  exact ⟨table row21A, table row21B, table row21C,
    rectA, rectB, rectC, dAB, dAC, dBC, cA, cB, cC⟩

end PlaneBox
