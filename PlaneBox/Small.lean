import PlaneBox.Final
import PlaneBox.Planes
import PlaneBox.Count7

/-!
# Stage 5: the two smallest sizes, and why q = 2 is different

(a) Three disjoint rectangle-free tables of size `n(q+1)` give a box-free block with
`n^2 + 3 n (q+1)` cells, whatever `n`; so the three tables need not come from sets
of numbers modulo `n`.
(b) The formula holds for every prime power `q ≥ 3`: `q = 3` and `q = 4` through the
tables of Planes.lean, larger `q` through Stage 4.
(c) For `q = 2`, i.e. a `7 × 7 × 3` block with formula value 112, no box-free block is
that large: counting layers per place gives numbers whose sum is 112 and whose pair
sums are at most 63, which cannot exist (Count7.lean).
-/

namespace PlaneBox

open Finset Classical

section PlanesPart

variable {n q : ℕ}

/-- The block of three layers built from three tables A, B, C: a position of A is
filled in layers 0 and 1 (not layer 2), a position of B in layers 0 and 2 (not layer
1), a position of C in layers 1 and 2 (not layer 0), every other position only in
layer 0. -/
def block3 (A B C : Finset (Fin n × Fin n)) :
    Finset (Fin 3 × Fin n × Fin n) :=
  (univ : Finset (Fin 3 × Fin n × Fin n)).filter fun x =>
    if x.2 ∈ A then x.1 ≠ (2 : Fin 3)
    else if x.2 ∈ B then x.1 ≠ (1 : Fin 3)
    else if x.2 ∈ C then x.1 ≠ (0 : Fin 3)
    else x.1 = 0

lemma mem_block3 {A B C : Finset (Fin n × Fin n)} {x : Fin 3 × Fin n × Fin n} :
    x ∈ block3 A B C ↔
      if x.2 ∈ A then x.1 ≠ (2 : Fin 3) else if x.2 ∈ B then x.1 ≠ (1 : Fin 3)
        else if x.2 ∈ C then x.1 ≠ (0 : Fin 3) else x.1 = 0 := by
  simp only [block3, mem_filter, mem_univ, true_and]

/-- If the two layers `i < j` are both filled at a place `(r, c)`, then `(r, c)` lies in
the table belonging to the pair `(i, j)`: A for (0,1), B for (0,2), C for (1,2). -/
lemma block3_pair {A B C : Finset (Fin n × Fin n)}
    {i j : Fin 3} {r c : Fin n} (hij : i < j)
    (hi : (i, r, c) ∈ block3 A B C) (hj : (j, r, c) ∈ block3 A B C) :
    ((i = (0 : Fin 3) ∧ j = (1 : Fin 3) ∧ (r, c) ∈ A) ∨ (i = (0 : Fin 3) ∧ j = (2 : Fin 3) ∧ (r, c) ∈ B)
      ∨ (i = (1 : Fin 3) ∧ j = (2 : Fin 3) ∧ (r, c) ∈ C)) := by
  have hi' : if (r, c) ∈ A then i ≠ (2 : Fin 3) else if (r, c) ∈ B then i ≠ (1 : Fin 3)
    else if (r, c) ∈ C then i ≠ (0 : Fin 3) else i = 0 := mem_block3.mp hi
  have hj' : if (r, c) ∈ A then j ≠ (2 : Fin 3) else if (r, c) ∈ B then j ≠ (1 : Fin 3)
    else if (r, c) ∈ C then j ≠ (0 : Fin 3) else j = 0 := mem_block3.mp hj
  have hne2 : ∀ k : Fin 3, k ≠ (2 : Fin 3) → k = 0 ∨ k = 1 := by decide
  have hne1 : ∀ k : Fin 3, k ≠ (1 : Fin 3) → k = 0 ∨ k = 2 := by decide
  have hne0 : ∀ k : Fin 3, k ≠ (0 : Fin 3) → k = 1 ∨ k = 2 := by decide
  by_cases hA' : (r, c) ∈ A
  · -- Both layers avoid layer 2; with i < j they are 0 and 1.
    simp only [hA', if_true] at hi' hj'
    rcases hne2 i hi' with rfl | rfl
    · rcases hne2 j hj' with rfl | rfl
      · exact absurd hij (by decide)
      · exact Or.inl ⟨rfl, rfl, hA'⟩
    · rcases hne2 j hj' with rfl | rfl
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
  · by_cases hB' : (r, c) ∈ B
    · -- Both layers avoid layer 1; with i < j they are 0 and 2.
      simp only [hA', if_false, hB', if_true] at hi' hj'
      rcases hne1 i hi' with rfl | rfl
      · rcases hne1 j hj' with rfl | rfl
        · exact absurd hij (by decide)
        · exact Or.inr (Or.inl ⟨rfl, rfl, hB'⟩)
      · rcases hne1 j hj' with rfl | rfl
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
    · by_cases hC' : (r, c) ∈ C
      · -- Both layers avoid layer 0; with i < j they are 1 and 2.
        simp only [hA', if_false, hB', if_false, hC', if_true] at hi' hj'
        rcases hne0 i hi' with rfl | rfl
        · rcases hne0 j hj' with rfl | rfl
          · exact absurd hij (by decide)
          · exact Or.inr (Or.inr ⟨rfl, rfl, hC'⟩)
        · rcases hne0 j hj' with rfl | rfl
          · exact absurd hij (by decide)
          · exact absurd hij (by decide)
      · -- Both layers are layer 0, contradicting i < j.
        simp only [hA', if_false, hB', if_false, hC', if_false] at hi' hj'
        subst hi'; subst hj'
        exact absurd hij (by decide)

/-- The number of filled layers above a place `p` is 2 when `p` lies in one of the three
tables and 1 otherwise. -/
private lemma fin3_cases (l : Fin 3) :
    l = (0 : Fin 3) ∨ l = (1 : Fin 3) ∨ l = (2 : Fin 3) := by
  have h : ∀ k : Fin 3, k = (0 : Fin 3) ∨ k = (1 : Fin 3) ∨ k = (2 : Fin 3) := by decide
  exact h l

/-- The number of filled layers above a place `p` is 2 when `p` lies in one of the three
tables and 1 otherwise. -/
lemma block3_Lset_card {A B C : Finset (Fin n × Fin n)} {p : Fin n × Fin n} :
    #(Lset (block3 A B C) p)
      = if p ∈ A then 2 else if p ∈ B then 2 else if p ∈ C then 2 else 1 := by
  by_cases hA' : p ∈ A
  · -- `p ∈ A`: the filled layers are exactly 0 and 1.
    have heq : Lset (block3 A B C) p = ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) := by
      ext l
      simp only [mem_Lset, mem_block3, hA', if_true]
      rcases fin3_cases l with rfl | rfl | rfl <;> decide
    rw [heq]
    have hcard : #({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)) = 2 := by decide
    simp only [hA', if_true, hcard]
  · -- `p ∉ A`, `p ∈ B`: the filled layers are exactly 0 and 2.
    by_cases hB' : p ∈ B
    · have heq : Lset (block3 A B C) p = ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
        ext l
        simp only [mem_Lset, mem_block3, hA', if_false, hB', if_true]
        rcases fin3_cases l with rfl | rfl | rfl <;> decide
      rw [heq]
      have hcard : #({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) = 2 := by decide
      simp only [hA', if_false, hB', if_true, hcard]
    · -- `p ∉ A ∪ B`, `p ∈ C`: the filled layers are exactly 1 and 2.
      by_cases hC' : p ∈ C
      · have heq : Lset (block3 A B C) p = ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
          ext l
          simp only [mem_Lset, mem_block3, hA', if_false, hB', if_false, hC', if_true]
          rcases fin3_cases l with rfl | rfl | rfl <;> decide
        rw [heq]
        have hcard : #({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) = 2 := by decide
        simp only [hA', if_false, hB', if_false, hC', if_true, hcard]
      · -- `p ∉ A ∪ B ∪ C`: only layer 0 is filled.
        have heq : Lset (block3 A B C) p = ({(0 : Fin 3)} : Finset (Fin 3)) := by
          ext l
          simp only [mem_Lset, mem_block3, hA', if_false, hB', if_false, hC', if_false]
          rcases fin3_cases l with rfl | rfl | rfl <;> decide
        rw [heq]
        have hcard : #({(0 : Fin 3)} : Finset (Fin 3)) = 1 := by decide
        simp only [hA', if_false, hB', if_false, hC', if_false, hcard]

/-- The block built from three rectangle-free tables has no filled box: a box uses two
layers `i < j`, and then all four of its corners lie in the single table belonging to
`(i, j)`. -/
lemma block3_noBox {n q : ℕ} (A B C : Finset (Fin n × Fin n))
    (hA : RectFree A) (hB : RectFree B) (hC : RectFree C) : ¬ HasBox3 (block3 A B C) := by
  rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12, c111, c112, c121, c122, c211, c212,
    c221, c222⟩
  -- The pair of layers x₁ < x₂ decides one table; every corner then lies in that table.
  have p1 := block3_pair hx12 c111 c211
  have p2 := block3_pair hx12 c112 c212
  have p3 := block3_pair hx12 c121 c221
  have p4 := block3_pair hx12 c122 c222
  rcases p1 with ⟨h1i, h1j, hm⟩ | ⟨h1i, h1j, hm⟩ | ⟨h1i, h1j, hm⟩
  · -- The pair is (0, 1): all four corners lie in A.
    subst h1i; subst h1j
    have q2 : (y₁, z₂) ∈ A := by
      rcases p2 with ⟨h2i, h2j, ha⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩
      · exact ha
      · omega
      · omega
    have q3 : (y₂, z₁) ∈ A := by
      rcases p3 with ⟨h2i, h2j, ha⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩
      · exact ha
      · omega
      · omega
    have q4 : (y₂, z₂) ∈ A := by
      rcases p4 with ⟨h2i, h2j, ha⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩
      · exact ha
      · omega
      · omega
    exact absurd ⟨hm, q2, q3, q4⟩ (hA y₁ y₂ z₁ z₂ hy12 hz12)
  · -- The pair is (0, 2): all four corners lie in B.
    subst h1i; subst h1j
    have q2 : (y₁, z₂) ∈ B := by
      rcases p2 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hb⟩ | ⟨h2i, h2j, _⟩
      · omega
      · exact hb
      · omega
    have q3 : (y₂, z₁) ∈ B := by
      rcases p3 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hb⟩ | ⟨h2i, h2j, _⟩
      · omega
      · exact hb
      · omega
    have q4 : (y₂, z₂) ∈ B := by
      rcases p4 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hb⟩ | ⟨h2i, h2j, _⟩
      · omega
      · exact hb
      · omega
    exact absurd ⟨hm, q2, q3, q4⟩ (hB y₁ y₂ z₁ z₂ hy12 hz12)
  · -- The pair is (1, 2): all four corners lie in C.
    subst h1i; subst h1j
    have q2 : (y₁, z₂) ∈ C := by
      rcases p2 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hc⟩
      · omega
      · omega
      · exact hc
    have q3 : (y₂, z₁) ∈ C := by
      rcases p3 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hc⟩
      · omega
      · omega
      · exact hc
    have q4 : (y₂, z₂) ∈ C := by
      rcases p4 with ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, _⟩ | ⟨h2i, h2j, hc⟩
      · omega
      · omega
      · exact hc
    exact absurd ⟨hm, q2, q3, q4⟩ (hC y₁ y₂ z₁ z₂ hy12 hz12)

/-- The size of the block: every place contributes one filled layer, plus one more if it
lies in a table. -/
lemma block3_card {n q : ℕ} (A B C : Finset (Fin n × Fin n))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    #(block3 A B C) = n ^ 2 + 3 * (n * (q + 1)) ↔
      A.card + B.card + C.card = 3 * (n * (q + 1)) := by
  have hsum : ∀ p ∈ (univ : Finset (Fin n × Fin n)),
      #(Lset (block3 A B C) p)
        = 1 + ((if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0)
            + (if p ∈ C then 1 else 0)) := by
    intro p _
    rw [block3_Lset_card]
    have disjAB := Finset.disjoint_left.mp hAB
    have disjAC := Finset.disjoint_left.mp hAC
    have disjBC := Finset.disjoint_left.mp hBC
    by_cases hA' : p ∈ A
    · -- In A: not in B, not in C. Both sides are 2.
      simp only [hA', if_true, disjAB hA', if_false, disjAC hA', if_false]
    · by_cases hB' : p ∈ B
      · -- In B (not A): not in C. Both sides are 2.
        have hC' : p ∉ C := fun hc => disjBC hB' hc
        simp only [hA', if_false, hB', if_true, hC', if_false]
      · by_cases hC' : p ∈ C
        · -- In C (not A, not B). Both sides are 2.
          simp only [hA', if_false, hB', if_false, hC', if_true]
        · -- In none: all indicators vanish. Both sides are 1.
          simp only [hA', if_false, hB', if_false, hC', if_false]
  have key : ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset (block3 A B C) p)
      = n * n + (A.card + B.card + C.card) := by
    rw [show (∑ p ∈ (univ : Finset (Fin n × Fin n)),
          #(Lset (block3 A B C) p))
        = ∑ p ∈ (univ : Finset (Fin n × Fin n)),
          (1 + ((if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0)
            + (if p ∈ C then 1 else 0))) from sum_congr rfl hsum]
    have hc : ∀ T : Finset (Fin n × Fin n), ∑ p ∈ (univ : Finset (Fin n × Fin n)),
        (if p ∈ T then 1 else 0) = T.card := by
      intro T
      rw [← card_filter]
      congr 1
      ext p
      simp only [mem_univ, true_and, mem_filter]
    have hconst : ∑ _p ∈ (univ : Finset (Fin n × Fin n)), (1 : ℕ) = n * n := by
      rw [sum_const_nat (fun _ _ => rfl)]
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one]
    have hbc : ∑ p ∈ (univ : Finset (Fin n × Fin n)),
        ((if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0)
          + (if p ∈ C then 1 else 0)) = (A.card + B.card) + C.card := by
      rw [sum_add_distrib, sum_add_distrib]
      rw [← hc, ← hc, ← hc]
    have hsplit : ∑ p ∈ (univ : Finset (Fin n × Fin n)),
        (1 + ((if p ∈ A then 1 else 0) + (if p ∈ B then 1 else 0)
          + (if p ∈ C then 1 else 0)))
        = (∑ _p ∈ (univ : Finset (Fin n × Fin n)), (1 : ℕ))
          + ((A.card + B.card) + C.card) := by
      rw [sum_add_distrib, hbc]
    rw [hsplit, hconst]
  have hsize : #(block3 A B C) = ∑ p ∈ (univ : Finset (Fin n × Fin n)),
      #(Lset (block3 A B C) p) := card_eq_sum_card_Lset _
  rw [hsize, key]
  have hconst' : ∑ _p ∈ (univ : Finset (Fin n × Fin n)), (1 : ℕ) = n * n := by
    rw [sum_const_nat (fun _ _ => rfl)]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one]
  constructor <;> intro h
  · rw [show (n : ℕ) ^ 2 = n * n from by ring] at *
    omega
  · rw [show (n : ℕ) ^ 2 = n * n from by ring] at *
    omega

end PlanesPart

/-- (a) Three disjoint rectangle-free tables of size `n(q+1)` are enough: the block they
build has no box and exactly the formula-many cells. -/
theorem isGreatest_of_planes {n q : ℕ} (hn : n = q ^ 2 + q + 1)
    (A B C : Finset (Fin n × Fin n))
    (hA : RectFree A) (hB : RectFree B) (hC : RectFree C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (cA : A.card = n * (q + 1)) (cB : B.card = n * (q + 1)) (cC : C.card = n * (q + 1)) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  constructor
  · -- The block belongs to the sizes.
    refine ⟨block3 A B C, block3_noBox (q := q) (n := n) A B C hA hB hC, ?_⟩
    exact (block3_card A B C hAB hAC hBC).mpr (by rw [cA, cB, cC]; ring)
  · -- Nothing bigger occurs: the upper bound of Stage 1.
    intro m hm
    rcases hm with ⟨S, hS, rfl⟩
    have hle := card_le_plane hn S hS
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    rw [hchoose] at hle
    exact hle

/-- (b) The formula holds for every prime power `q ≥ 3`. -/
theorem exact_all {n q : ℕ} (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (h3 : 3 ≤ q) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  rcases Nat.lt_or_ge q 5 with hlt | hge
  · -- q = 3 or q = 4: use the tables of Planes.lean through part (a).
    have hq3 : q = 3 ∨ q = 4 := by omega
    rcases hq3 with rfl | rfl <;> subst hn
    · obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, cA, cB, cC⟩ := planes_13
      have hn' : (3 ^ 2 + 3 + 1) = 3 ^ 2 + 3 + 1 := rfl
      exact isGreatest_of_planes hn' A B C hA hB hC hAB hAC hBC cA cB cC
    · obtain ⟨A, B, C, hA, hB, hC, hAB, hAC, hBC, cA, cB, cC⟩ := planes_21
      have hn' : (4 ^ 2 + 4 + 1) = 4 ^ 2 + 4 + 1 := rfl
      exact isGreatest_of_planes hn' A B C hA hB hC hAB hAC hBC cA cB cC
  · -- q ≥ 5: Stage 4.
    have h5 : 5 ≤ q := by omega
    exact exact_plane hn hq h5

/-- (c) For `q = 2` the formula fails: there is no box-free `7 × 7 × 3` block with
112 cells, since a block with that many cells would give numbers of filled layers per
place summing to 112 whose pair sums are at most 63. -/
theorem not_two : ¬ IsGreatest (Sizes3 3 7 7) (7 ^ 2 + 3 * (7 * (2 + 1))) := by
  rintro ⟨hmem, _⟩
  simp only [Sizes3, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨S, hS, hcard⟩
  -- The layers per place: their sum is the number of cells.
  have hn : (7 : ℕ) = 2 ^ 2 + 2 + 1 := by decide
  have hsum : ∑ p : Fin 7 × Fin 7, #(Lset S p) = 112 := by
    rw [← card_eq_sum_card_Lset S, hcard]
    norm_num
  -- The pair sum: each of the three layer pairs has at most 7 * 3 = 21 shared places.
  have hpair : ∑ p : Fin 7 × Fin 7, Nat.choose #(Lset S p) 2 ≤ 63 := by
    rw [sum_choose_card_Lset_eq_sum_pairPlaces]
    have hbnd : ∀ ij ∈ (univ : Finset (Fin 3)).powersetCard 2,
        #((univ : Finset (Fin 7 × Fin 7)).bipartiteBelow
            (fun (p : Fin 7 × Fin 7) (ij : Finset (Fin 3)) =>
              ∀ i ∈ ij, (i, p.1, p.2) ∈ S) ij) ≤ 21 := by
      intro ij hij
      rw [mem_powersetCard] at hij
      obtain ⟨_, hcard⟩ := hij
      obtain ⟨i, j, hinj, hijij⟩ := (card_eq_two).mp hcard
      subst hijij
      have him : i ∈ ({i, j} : Finset (Fin 3)) := by simp
      have hjm : j ∈ ({i, j} : Finset (Fin 3)) := by simp
      have heq : ((univ : Finset (Fin 7 × Fin 7)).bipartiteBelow
            (fun (p : Fin 7 × Fin 7) (ij : Finset (Fin 3)) =>
              ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j}) = pairPlaces S i j := by
        ext p
        simp only [mem_bipartiteBelow, mem_univ, true_and, mem_pairPlaces]
        constructor
        · intro h; exact ⟨h i him, h j hjm⟩
        · rintro ⟨h1, h2⟩ k hk
          have : k = i ∨ k = j := by simpa using hk
          rcases this with rfl | rfl
          · exact h1
          · exact h2
      rw [heq]
      have hle := card_pairPlaces_le hn hS hinj
      norm_num at hle ⊢
      exact hle
    calc ∑ ij ∈ (univ : Finset (Fin 3)).powersetCard 2, _
        ≤ ∑ ij ∈ (univ : Finset (Fin 3)).powersetCard 2, 21 :=
          sum_le_sum fun ij hij => hbnd ij hij
      _ = #((univ : Finset (Fin 3)).powersetCard 2) * 21 := sum_const_nat (fun _ _ => rfl)
      _ ≤ 63 := by
        have hchoose : #((univ : Finset (Fin 3)).powersetCard 2) = 3 := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          norm_num
        omega
  -- The two counting facts cannot hold at once.
  have hcardF : Fintype.card (Fin 7 × Fin 7) = 49 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  exact no_such_counts (fun p => #(Lset S p)) hcardF hsum hpair

end PlaneBox
