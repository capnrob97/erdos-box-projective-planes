import PlaneBox.Layers
import PlaneBox.BlockB

/-!
# Stage 6: blocks with any number of layers
-/

namespace PlaneBox

/-- (a) The number of cells of the block built from the tables. -/
theorem thick_card {a n m : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hm : ∀ i j, i < j → (T i j).card = m) :
    (thick T).card = n ^ 2 + a.choose 2 * m := by
  rw [card_by_place]
  refine sum_counts T hT hm
    (fun p => (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick T).card) ?h2 ?h1
  · intro i j hij p hp
    exact count_two T hT hij hp
  · intro p hp
    exact count_one ha T hp

/-- (b) Enough disjoint tables of the largest size make the formula exact, for any number
`a ≥ 1` of layers. -/
theorem exact_layers {a n q : ℕ} (ha : 0 < a) (hn : n = q ^ 2 + q + 1)
    (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree (T i j))
    (hm : ∀ i j, i < j → (T i j).card = n * (q + 1)) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) := by
  refine ⟨⟨thick T, thick_noBox T hT hR, ?_⟩, fun b hb => ?_⟩
  · exact thick_card ha T hT hm
  · obtain ⟨S, hSn, hSc⟩ := hb
    rw [← hSc]
    exact card_le_plane hn S hSn

/-- The table of a set `D` of differences modulo `n`: the places `(y, z)` with `z - y ∈ D`. -/
def dTable {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => d3 p.1 p.2 ∈ D

lemma mem_dTable {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {p : Fin n × Fin n} :
    p ∈ dTable D ↔ d3 p.1 p.2 ∈ D := by simp [dTable]

/-- Disjoint sets give disjoint tables. -/
lemma disjoint_dTable {n : ℕ} [NeZero n] {A B : Finset (ZMod n)}
    (hAB : Disjoint A B) : Disjoint (dTable A) (dTable B) := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  exact Finset.disjoint_left.mp hAB (mem_dTable.mp hpA) (mem_dTable.mp hpB)

/-- `DistinctDiffs` gives a table without rectangles. -/
lemma rectFree_dTable {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : DistinctDiffs D) : RectFree (dTable D) := by
  intro x₁ x₂ y₁ y₂ hx hy hmem
  rcases hmem with ⟨h11, h12, h21, h22⟩
  exact rect_contra D hD x₁ x₂ y₁ y₂ (ne_of_lt hx) (ne_of_lt hy)
    (mem_dTable.mp h11) (mem_dTable.mp h12) (mem_dTable.mp h21) (mem_dTable.mp h22)

/-- The sigma-typed version of `dTable`, used only for counting. -/
def dSigma {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    Finset (Σ _ : Fin n, Fin n) :=
  Finset.sigma (Finset.univ : Finset (Fin n)) fun y =>
    (Finset.univ : Finset (Fin n)).filter fun z => d3 y z ∈ D

/-- The size of the table: `n` rows with `#D` places each. -/
lemma card_dTable {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    (dTable D).card = n * D.card := by
  have hsigma : (dSigma D).card = n * D.card := by
    simp only [dSigma, Finset.card_sigma]
    rw [Finset.sum_congr rfl (fun y _ => card_z_filter D y)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  have hbij : (dSigma D).card = (dTable D).card := by
    apply Finset.card_bij (fun x _ => (x.1, x.2))
    · intro x hx
      simp only [dSigma] at hx
      have hxf : d3 x.1 x.2 ∈ D := (Finset.mem_filter.mp ((Finset.mem_sigma.mp hx).2)).2
      exact mem_dTable.mpr hxf
    · intro a b ha hb hab
      exact Sigma.ext (by simpa using congrArg Prod.fst hab)
        (by simpa using congrArg Prod.snd hab)
    · intro p hp
      refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
      simp only [dSigma, Finset.mem_sigma, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_univ _, mem_dTable.mp hp⟩
  rw [← hbij, hsigma]

/-- (c) The same with sets of numbers modulo `n`: the tables come from the differences. -/
theorem exact_layers_of_sets {a n q : ℕ} [NeZero n] (ha : 0 < a) (hn : n = q ^ 2 + q + 1)
    (D : Fin a → Fin a → Finset (ZMod n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (D i j) (D k l))
    (hD : ∀ i j, i < j → DistinctDiffs (D i j))
    (hm : ∀ i j, i < j → (D i j).card = q + 1) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) := by
  exact exact_layers ha hn (fun i j => dTable (D i j))
    (fun i j k l hij hkl hne => disjoint_dTable (hT i j k l hij hkl hne))
    (fun i j hij => rectFree_dTable (hD i j hij))
    (fun i j hij => by rw [card_dTable, hm i j hij])

/-- The table numbers for the layers 0 and 1. -/
def D01 : Finset (ZMod 73) := {0, 1, 3, 7, 15, 31, 36, 54, 63}

/-- The table numbers for the layers 0 and 2. -/
def D02 : Finset (ZMod 73) := {2, 5, 11, 18, 22, 23, 37, 45, 47}

/-- The table numbers for the layers 0 and 3. -/
def D03 : Finset (ZMod 73) := {4, 6, 9, 13, 19, 27, 38, 39, 55}

/-- The table numbers for the layers 1 and 2. -/
def D12 : Finset (ZMod 73) := {8, 17, 35, 40, 56, 64, 68, 70, 71}

/-- The table numbers for the layers 1 and 3. -/
def D13 : Finset (ZMod 73) := {10, 14, 20, 21, 29, 41, 43, 46, 59}

/-- The table numbers for the layers 2 and 3. -/
def D23 : Finset (ZMod 73) := {12, 25, 28, 30, 42, 50, 51, 57, 61}

/-- One set for each pair of layers; the empty set elsewhere. -/
def D4 : Fin 4 → Fin 4 → Finset (ZMod 73)
  | ⟨0, _⟩, ⟨1, _⟩ => D01
  | ⟨0, _⟩, ⟨2, _⟩ => D02
  | ⟨0, _⟩, ⟨3, _⟩ => D03
  | ⟨1, _⟩, ⟨2, _⟩ => D12
  | ⟨1, _⟩, ⟨3, _⟩ => D13
  | ⟨2, _⟩, ⟨3, _⟩ => D23
  | _, _ => ∅

private theorem d4_01 : D4 (⟨0, by decide⟩ : Fin 4) (⟨1, by decide⟩ : Fin 4) = D01 := by decide

private theorem d4_02 : D4 (⟨0, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = D02 := by decide

private theorem d4_03 : D4 (⟨0, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 4) = D03 := by decide

private theorem d4_12 : D4 (⟨1, by decide⟩ : Fin 4) (⟨2, by decide⟩ : Fin 4) = D12 := by decide

private theorem d4_13 : D4 (⟨1, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 4) = D13 := by decide

private theorem d4_23 : D4 (⟨2, by decide⟩ : Fin 4) (⟨3, by decide⟩ : Fin 4) = D23 := by decide

private theorem disj_01_02 : Disjoint D01 D02 := by decide

private theorem disj_01_03 : Disjoint D01 D03 := by decide

private theorem disj_01_12 : Disjoint D01 D12 := by decide

private theorem disj_01_13 : Disjoint D01 D13 := by decide

private theorem disj_01_23 : Disjoint D01 D23 := by decide

private theorem disj_02_03 : Disjoint D02 D03 := by decide

private theorem disj_02_12 : Disjoint D02 D12 := by decide

private theorem disj_02_13 : Disjoint D02 D13 := by decide

private theorem disj_02_23 : Disjoint D02 D23 := by decide

private theorem disj_03_12 : Disjoint D03 D12 := by decide

private theorem disj_03_13 : Disjoint D03 D13 := by decide

private theorem disj_03_23 : Disjoint D03 D23 := by decide

private theorem disj_12_13 : Disjoint D12 D13 := by decide

private theorem disj_12_23 : Disjoint D12 D23 := by decide

private theorem disj_13_23 : Disjoint D13 D23 := by decide

set_option maxRecDepth 50000 in
private theorem distinct_01 : DistinctDiffs D01 := by
  unfold DistinctDiffs
  decide

set_option maxRecDepth 50000 in
private theorem distinct_02 : DistinctDiffs D02 := by
  unfold DistinctDiffs
  decide

set_option maxRecDepth 50000 in
private theorem distinct_03 : DistinctDiffs D03 := by
  unfold DistinctDiffs
  decide

set_option maxRecDepth 50000 in
private theorem distinct_12 : DistinctDiffs D12 := by
  unfold DistinctDiffs
  decide

set_option maxRecDepth 50000 in
private theorem distinct_13 : DistinctDiffs D13 := by
  unfold DistinctDiffs
  decide

set_option maxRecDepth 50000 in
private theorem distinct_23 : DistinctDiffs D23 := by
  unfold DistinctDiffs
  decide

set_option maxHeartbeats 4000000 in
theorem d4_disjoint : ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) →
    Disjoint (D4 i j) (D4 k l) := by decide

theorem d4_distinct : ∀ i j : Fin 4, i < j → DistinctDiffs (D4 i j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | simp only [D4]
      exact distinct_01
    | simp only [D4]
      exact distinct_02
    | simp only [D4]
      exact distinct_03
    | simp only [D4]
      exact distinct_12
    | simp only [D4]
      exact distinct_13
    | simp only [D4]
      exact distinct_23

theorem d4_card : ∀ i j : Fin 4, i < j → (D4 i j).card = 8 + 1 := by decide

/-- (d) A first size with four layers: q = 8, n = 73. -/
theorem exact_four_73 :
    IsGreatest (Sizes3 4 73 73) (73 ^ 2 + 6 * (73 * (8 + 1))) := by
  have hn : 73 = 8 ^ 2 + 8 + 1 := by norm_num
  refine exact_layers_of_sets (by decide) hn D4 d4_disjoint d4_distinct ?hm
  intro i j hij
  have hc := d4_card i j hij
  omega

end PlaneBox
