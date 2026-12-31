import PlaneBox.Planes
import PlaneBox.UpperA

/-!
# Blocks with any number of layers: the pieces

The block built from one table for each pair of layers. Proved by Bugsy (no box, the total)
and Floyd (the layers at each place).
-/

namespace PlaneBox

open Classical in
/-- The block with `a` layers from one table `T i j` for each pair of layers i < j: a position of
`T i j` is filled in the layers i and j, every other position only in layer 0. -/
noncomputable def thick {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n)) :
    Finset (Fin a × Fin n × Fin n) :=
  Finset.univ.filter fun x =>
    (∃ i j, i < j ∧ x.2 ∈ T i j ∧ (x.1 = i ∨ x.1 = j)) ∨
      ((∀ i j, i < j → x.2 ∉ T i j) ∧ x.1.val = 0)

/-- A position that is filled in two layers i < j belongs to the table of this pair. -/
theorem mem_of_both {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin n × Fin n}
    (h1 : (i, p) ∈ thick T) (h2 : (j, p) ∈ thick T) : p ∈ T i j := by
  simp only [thick, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨k, l, hkl, hp, hk⟩ | ⟨hnb, hi0⟩
  · rcases h2 with ⟨k', l', hkl', hp', hk'⟩ | ⟨hnb', hj0⟩
    · by_cases hne : (k, l) = (k', l')
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.mp hne
        have hkey : (i, j) = (k, l) := by
          rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
          · exact absurd hij (lt_irrefl _)
          · rfl
          · exact absurd (lt_of_lt_of_le hij (le_of_lt hkl)) (lt_irrefl _)
          · exact absurd hij (lt_irrefl _)
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.mp hkey
        exact hp
      · have hd : Disjoint (T k l) (T k' l') := hT k l k' l' hkl hkl' hne
        exact absurd hp' (Finset.disjoint_left.1 hd hp)
    · exact absurd hp (hnb' k l hkl)
  · rcases h2 with ⟨k', l', hkl', hp', hk'⟩ | ⟨hnb', hj0⟩
    · exact absurd hp' (hnb k' l' hkl')
    · have hij' : i = j := Fin.ext (by simp [hi0, hj0])
      rw [hij'] at hij
      exact absurd hij (lt_irrefl _)

/-- If all tables are free of rectangles and pairwise disjoint, the block has no box. -/
theorem thick_noBox {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree (T i j)) : ¬ HasBox3 (thick T) := by
  intro hbox
  rcases hbox with ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx, hy, hz, h11, h12, h21, h22, h31, h32, h33, h34⟩
  have m1 : (y₁, z₁) ∈ T x₁ x₂ := mem_of_both T hT hx h11 h31
  have m2 : (y₂, z₁) ∈ T x₁ x₂ := mem_of_both T hT hx h21 h33
  have m3 : (y₁, z₂) ∈ T x₁ x₂ := mem_of_both T hT hx h12 h32
  have m4 : (y₂, z₂) ∈ T x₁ x₂ := mem_of_both T hT hx h22 h34
  exact hR x₁ x₂ hx y₁ y₂ z₁ z₂ hy hz ⟨m1, m3, m2, m4⟩

/-- A position in one of the tables is filled in exactly two layers. -/
theorem layers_two {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin n × Fin n} (hp : p ∈ T i j) :
    ∀ k : Fin a, (k, p) ∈ thick T ↔ k = i ∨ k = j := by
  intro k
  simp only [thick, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    cases h with
    | inl e =>
      obtain ⟨i', j', hij', hp', hpos⟩ := e
      have heq : (i', j') = (i, j) := by
        by_contra hne
        have hd := hT i' j' i j hij' hij hne
        exact (Finset.disjoint_left.mp hd hp') hp
      cases heq
      exact hpos
    | inr h0 =>
      exact (h0.1 i j hij hp).elim
  · intro h
    exact Or.inl ⟨i, j, hij, hp, h⟩

/-- A position in no table is filled in layer 0 only. -/
theorem layers_one {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    {p : Fin n × Fin n} (hp : ∀ i j, i < j → p ∉ T i j) :
    ∀ k : Fin a, (k, p) ∈ thick T ↔ k.val = 0 := by
  intro k
  simp only [thick, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    cases h with
    | inl e =>
      obtain ⟨i', j', hij', hp', _⟩ := e
      exact ((hp i' j' hij') hp').elim
    | inr h0 =>
      exact h0.2
  · intro h
    exact Or.inr ⟨hp, h⟩

/-- (a) A position in one of the tables has exactly two filled layers. -/
theorem count_two {a n : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin n × Fin n} (hp : p ∈ T i j) :
    (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick T).card = 2 := by
  have H : Finset.univ.filter (fun k : Fin a => (k, p) ∈ thick T) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact (layers_two T hT hij hp k)
  rw [H]
  have hne : i ≠ j := by
    rintro rfl
    exact Fin.lt_irrefl _ hij
  exact Finset.card_pair hne

/-- (b) A position in no table has exactly one filled layer. -/
theorem count_one {a n : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin n × Fin n))
    {p : Fin n × Fin n} (hp : ∀ i j, i < j → p ∉ T i j) :
    (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick T).card = 1 := by
  have H : Finset.univ.filter (fun k : Fin a => (k, p) ∈ thick T) = {⟨0, ha⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [layers_one T hp k, Fin.ext_iff]
  rw [H]
  exact Finset.card_singleton _

/-- (c) Count the cells of a block place by place. -/
theorem card_by_place {a n : ℕ} (S : Finset (Fin a × Fin n × Fin n)) :
    S.card = ∑ p : Fin n × Fin n, (Finset.univ.filter fun k : Fin a => (k, p) ∈ S).card := by
  have hL : S.card = ∑ x : Fin a × Fin n × Fin n, if x ∈ S then 1 else 0 := by
    rw [show S = (Finset.univ : Finset (Fin a × Fin n × Fin n)).filter (fun x => x ∈ S) from (by ext x; simp),
        Finset.card_filter (fun x => x ∈ S) (Finset.univ : Finset (Fin a × Fin n × Fin n))]
    simp
  have hR : (∑ p : Fin n × Fin n, (Finset.univ.filter (fun k : Fin a => (k, p) ∈ S)).card) =
          (∑ p : Fin n × Fin n, ∑ k : Fin a, if (k, p) ∈ S then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_filter (fun k : Fin a => (k, p) ∈ S) (Finset.univ : Finset (Fin a))]
  rw [hL, hR]
  rw [Fintype.sum_prod_type (fun x : Fin a × Fin n × Fin n => if x ∈ S then 1 else 0)]
  rw [Finset.sum_comm]

/-- There are `a.choose 2` pairs of layers i < j. -/
theorem pairs_card (a : ℕ) :
    ((Finset.univ : Finset (Fin a × Fin a)).filter fun x => x.1 < x.2).card = a.choose 2 := by
  rw [Nat.choose_two_right]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have inner (i : Fin a) : ∑ j : Fin a, (if i < j then 1 else 0) = a - 1 - (i : ℕ) := by
    rw [← Finset.card_filter]
    have hio : (Finset.univ : Finset (Fin a)).filter (fun j => i < j) = Finset.Ioi i := by
      ext j; simp [Finset.mem_Ioi]
    rw [hio, Fin.card_Ioi]
  have h1 : (∑ x : Fin a, ∑ y : Fin a, if (x, y).1 < (x, y).2 then 1 else 0)
      = ∑ x : Fin a, (a - 1 - (x : ℕ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact inner i
  rw [h1, Fin.sum_univ_eq_sum_range (fun k => a - 1 - k)]
  rw [← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun k => k) a

/-- If the places in the tables count 2, all other places count 1, and every table has `m` places,
then the sum over all places is `n ^ 2 + a.choose 2 * m`. -/
theorem sum_counts {a n m : ℕ} (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hm : ∀ i j, i < j → (T i j).card = m) (c : Fin n × Fin n → ℕ)
    (h2 : ∀ i j, i < j → ∀ p ∈ T i j, c p = 2)
    (h1 : ∀ p, (∀ i j, i < j → p ∉ T i j) → c p = 1) :
    ∑ p, c p = n ^ 2 + a.choose 2 * m := by
  classical
  let P : Finset (Fin a × Fin a) := Finset.univ.filter fun x => x.1 < x.2
  let U : Finset (Fin n × Fin n) := P.biUnion fun ij => T ij.1 ij.2
  have key : ∀ x ∈ P, x.1 < x.2 := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hPD : (P : Set (Fin a × Fin a)).PairwiseDisjoint (fun ij => T ij.1 ij.2) := by
    intro i hi j hj hij
    exact hT i.1 i.2 j.1 j.2 (key i hi) (key j hj) hij
  have hU : U.card = a.choose 2 * m := by
    have hUnfold : U = P.biUnion (fun ij => T ij.1 ij.2) := rfl
    rw [hUnfold, Finset.card_biUnion hPD]
    have hsum : ∑ u ∈ P, (T u.1 u.2).card = P.card * m := by
      have : ∀ u ∈ P, (T u.1 u.2).card = m := by
        intro u hu
        exact hm u.1 u.2 (key u hu)
      rw [Finset.sum_const_nat this]
    rw [hsum]
    have hPdef : P = (Finset.univ : Finset (Fin a × Fin a)).filter fun x => x.1 < x.2 := rfl
    rw [hPdef, pairs_card]
  have hc : ∀ p, c p = 1 + (if p ∈ U then 1 else 0) := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨ij, hij, hpT⟩ := Finset.mem_biUnion.mp hp
      have hcp : c p = 2 := h2 ij.1 ij.2 (key ij hij) p hpT
      rw [if_pos hp]
      omega
    · have hnot : ∀ i j, i < j → p ∉ T i j := by
        intro i j hij hpin
        exact hp (Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hpin⟩)
      have hcp : c p = 1 := h1 p hnot
      rw [if_neg hp]
      omega
  have hsum1 : ∑ p : Fin n × Fin n, c p
      = ∑ p : Fin n × Fin n, (1 + (if p ∈ U then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact hc p
  rw [hsum1, Finset.sum_add_distrib]
  have hA : ∑ p : Fin n × Fin n, (1 : ℕ) = n ^ 2 := by
    rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hB : ∑ p : Fin n × Fin n, (if p ∈ U then 1 else 0) = U.card := by
    rw [← Finset.card_filter]
    congr 1
    ext q
    simp
  rw [hA, hB, hU]

end PlaneBox
