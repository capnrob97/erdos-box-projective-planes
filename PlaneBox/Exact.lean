import PlaneBox.Thicker
import PlaneBox.Limit

/-!
# Stage 7: exactly when the formula holds — the reverse direction
-/

namespace PlaneBox

open Finset Classical

variable {a n q : ℕ}

/-- Each bipartite-below set for a pair `{i, j}` is the corresponding `pairPlaces`. -/
private lemma bipartiteBelow_eq_pairPlaces (S : Finset (Fin a × Fin n × Fin n))
    {i j : Fin a} (hinj : i ≠ j) :
    ((univ : Finset (Fin n × Fin n)).bipartiteBelow
        (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j})
      = pairPlaces S i j := by
  ext p
  simp only [mem_bipartiteBelow, mem_univ, true_and, mem_pairPlaces]
  constructor
  · intro h; exact ⟨h i (by simp), h j (by simp)⟩
  · rintro ⟨h1, h2⟩ k hk
    have : k = i ∨ k = j := by simpa using hk
    rcases this with rfl | rfl
    · exact h1
    · exact h2

/-- The double-counting bound: `Σ_p C(#(Lset S p), 2) ≤ a.choose 2 * (n * (q + 1))`. -/
private lemma sum_choose_Lset_le (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)), Nat.choose #(Lset S p) 2
      ≤ a.choose 2 * (n * (q + 1)) := by
  calc ∑ p ∈ (univ : Finset (Fin n × Fin n)), Nat.choose #(Lset S p) 2
      = ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin n × Fin n)).bipartiteBelow
              (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij) :=
        sum_choose_card_Lset_eq_sum_pairPlaces S
    _ ≤ ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, n * (q + 1) := by
      refine sum_le_sum ?_
      intro ij hij
      rw [mem_powersetCard] at hij
      obtain ⟨_, hcard⟩ := hij
      obtain ⟨i, j, hinj, hijij⟩ := (card_eq_two).mp hcard
      subst hijij
      rw [bipartiteBelow_eq_pairPlaces S hinj]
      exact card_pairPlaces_le hn hS hinj
    _ = a.choose 2 * (n * (q + 1)) := by
      have hchoose : #((univ : Finset (Fin a)).powersetCard 2) = a.choose 2 := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [sum_const_nat (fun _ _ => rfl), hchoose]

/-- The total number of filled cells equals the sum of the numbers of filled layers per place. -/
private lemma sum_Lset_card_eq (S : Finset (Fin a × Fin n × Fin n)) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) = #S :=
  (card_eq_sum_card_Lset S).symm

/-- The number of places, as `n²`. -/
private lemma card_places : Fintype.card (Fin n × Fin n) = n ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]; ring

/-- The sum of filled-layer counts over all places equals `n² + C(a,2)·n(q+1)`, counted as a
`Fintype.card`. -/
private lemma sum_Lset_card_eq_card (S : Finset (Fin a × Fin n × Fin n))
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) :
    ∑ p, #(Lset S p) = Fintype.card (Fin n × Fin n) + a.choose 2 * (n * (q + 1)) := by
  have hsum : ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) = #S := sum_Lset_card_eq S
  have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := card_places
  omega

/-- Every place has at most two filled layers when the block is exact. -/
private lemma f_le_two (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) (p : Fin n × Fin n) :
    #(Lset S p) ≤ 2 := by
  have h1 : ∑ i, #(Lset S i) = Fintype.card (Fin n × Fin n)
      + a.choose 2 * (n * (q + 1)) := sum_Lset_card_eq_card S hc
  have h2 : ∑ p, (#(Lset S p)).choose 2 ≤ a.choose 2 * (n * (q + 1)) :=
    sum_choose_Lset_le hn S hS
  rcases one_or_two_of_sums (fun p => #(Lset S p)) _ h1 h2 p with h | h <;> omega

/-- If the block has exactly its upper-bound size, then every place has at most two filled
layers: a place with three or more layers would force the cell count above the bound. -/
private lemma layers_le_two (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) (p : Fin n × Fin n) :
    #(Lset S p) ≤ 2 :=
  f_le_two hn S hS hc p

/-- If two distinct layers are filled at `p`, then `p` lies in the table for that pair. -/
private lemma mem_pairPlaces_of_two {S : Finset (Fin a × Fin n × Fin n)}
    {i j : Fin a} {p : Fin n × Fin n} (_hij : i < j)
    (hi : (i, p.1, p.2) ∈ S) (hj : (j, p.1, p.2) ∈ S) : p ∈ pairPlaces S i j := by
  simpa [mem_pairPlaces] using ⟨hi, hj⟩

/-- Two different tables are disjoint: a shared place would have three filled layers or more. -/
private lemma tables_disjoint (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) :
    ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (pairPlaces S i j) (pairPlaces S k l) := by
  intro i j k l hij hkl hpq
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  -- Both pairs `{i, j}` and `{k, l}` lie in `Lset S p`, which has at most two members; so both
  -- equal it, and then the two pairs are equal — contradicting `(i,j) ≠ (k,l)`.
  have hij_ne : i ≠ j := ne_of_lt hij
  have hkl_ne : k ≠ l := ne_of_lt hkl
  have hsubij : ({i, j} : Finset (Fin a)) ⊆ Lset S p := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_Lset.mpr ((mem_pairPlaces.mp hp1).1)
    · exact mem_Lset.mpr ((mem_pairPlaces.mp hp1).2)
  have hsubkl : ({k, l} : Finset (Fin a)) ⊆ Lset S p := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_Lset.mpr ((mem_pairPlaces.mp hp2).1)
    · exact mem_Lset.mpr ((mem_pairPlaces.mp hp2).2)
  have hle2 : #(Lset S p) ≤ 2 := layers_le_two hn S hS hc p
  have hcardij : #({i, j} : Finset (Fin a)) = 2 := card_pair hij_ne
  have hcardkl : #({k, l} : Finset (Fin a)) = 2 := card_pair hkl_ne
  have heqij : ({i, j} : Finset (Fin a)) = Lset S p :=
    eq_of_subset_of_card_le hsubij (by omega)
  have heqkl : ({k, l} : Finset (Fin a)) = Lset S p :=
    eq_of_subset_of_card_le hsubkl (by omega)
  have hpairs : ({i, j} : Finset (Fin a)) = {k, l} := heqij.trans heqkl.symm
  -- `i ∈ {i,j} = {k,l}`, so `i = k` or `i = l`; the second contradicts `i < j`, `k < l`.
  have hi_mem : i ∈ ({k, l} : Finset (Fin a)) := by rw [← hpairs]; simp
  simp only [mem_insert, mem_singleton] at hi_mem
  rcases hi_mem with hik | hil
  · -- `i = k`: then `j ∈ {k,l} = {i,l}`, and `j ≠ i`, so `j = l`; hence `(i,j) = (k,l)`.
    have hj_mem : j ∈ ({k, l} : Finset (Fin a)) := by rw [← hpairs]; simp
    simp only [mem_insert, mem_singleton] at hj_mem
    rcases hj_mem with hjk | hjl
    · exact absurd (hik.trans hjk.symm) hij_ne
    · exact absurd (Prod.ext hik hjl) hpq
  · -- `i = l`: then `k < l = i < j`, and `j ∈ {k,l}` gives `j = k` or `j = l`; both contradict.
    have hj_mem : j ∈ ({k, l} : Finset (Fin a)) := by rw [← hpairs]; simp
    simp only [mem_insert, mem_singleton] at hj_mem
    rcases hj_mem with hjk | hjl
    · omega
    · omega

/-- Step 3: the sum of `C(#(Lset S p), 2)` over all places is EQUAL to `a.choose 2 * (n*(q+1))`.
Every place has one or two filled layers, so `f p = 1 + C(f p, 2)`; adding up and comparing with
the cell count gives the claim. -/
private lemma sum_choose_Lset_eq_card (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)), (#(Lset S p)).choose 2
      = a.choose 2 * (n * (q + 1)) := by
  have h1 : ∑ i, #(Lset S i) = Fintype.card (Fin n × Fin n)
      + a.choose 2 * (n * (q + 1)) := sum_Lset_card_eq_card S hc
  -- Each place has one or two filled layers, so `f p = 1 + C(f p, 2)`.
  have hstep : ∀ p ∈ (univ : Finset (Fin n × Fin n)),
      #(Lset S p) = 1 + (#(Lset S p)).choose 2 := by
    intro p _
    rcases one_or_two_of_sums (fun x => #(Lset S x)) _ h1
        (sum_choose_Lset_le hn S hS) p with h | h
    · rw [h]; decide
    · rw [h]; decide
  -- `card + ∑ C(f,2) = ∑ (1 + C(f,·)) = ∑ f`, so cancel `n²` from both sides.
  have hconst : ∑ p ∈ (univ : Finset (Fin n × Fin n)), (1 : ℕ)
      = Fintype.card (Fin n × Fin n) := by
    rw [sum_const_nat (fun _ _ => rfl), card_univ]; ring
  have hkey : Fintype.card (Fin n × Fin n)
      + ∑ p ∈ (univ : Finset (Fin n × Fin n)), (#(Lset S p)).choose 2
      = ∑ i, #(Lset S i) := by
    rw [← hconst, ← Finset.sum_add_distrib]
    exact sum_congr rfl (fun p hp => (hstep p hp).symm)
  have hgoal : Fintype.card (Fin n × Fin n)
      + ∑ p ∈ (univ : Finset (Fin n × Fin n)), (#(Lset S p)).choose 2
      = Fintype.card (Fin n × Fin n) + a.choose 2 * (n * (q + 1)) :=
    hkey.trans h1
  exact Nat.add_left_cancel hgoal

/-- (a) A block without a box that has the full number of cells gives one table for each pair of
layers: disjoint, without rectangles, and of the largest size. -/
theorem tables_of_block {a n q : ℕ} (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) :
    ∃ T : Fin a → Fin a → Finset (Fin n × Fin n),
      (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l)) ∧
      (∀ i j, i < j → RectFree (T i j)) ∧ ∀ i j, i < j → (T i j).card = n * (q + 1) := by
  use fun i j => pairPlaces S i j
  constructor
  · exact tables_disjoint hn S hS hc
  constructor
  · -- Each table is rectangle-free: a rectangle would be a box in S.
    intro i j hij
    exact rectfree_pairPlaces S hS (ne_of_lt hij)
  · -- Each table has exactly n(q+1) places: every table is at most this big and the total over all
    -- pairs of layers equals `a.choose 2 * (n*(q+1))`, so no single table can be short.
    intro i j hij
    have hij_ne2 : i ≠ j := ne_of_lt hij
    by_contra hlt
    have hne : #(pairPlaces S i j) ≠ n * (q + 1) := hlt
    have hle : #(pairPlaces S i j) ≤ n * (q + 1) :=
      card_pairPlaces_le hn hS hij_ne2
    have hsmall : #(pairPlaces S i j) < n * (q + 1) := Ne.lt_of_le hne hle
    -- `{i, j}` is one of the pairs.
    have himem : ({i, j} : Finset (Fin a)) ∈ (univ : Finset (Fin a)).powersetCard 2 := by
      rw [mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_pair hij_ne2⟩
    -- The table for `{i,j}` is the bipartiteBelow set of that pair, hence strictly short; every
    -- other one is at its bound. Summing gives a strict inequality.
    have hbb : ((univ : Finset (Fin n × Fin n)).bipartiteBelow
          (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j})
        = pairPlaces S i j := bipartiteBelow_eq_pairPlaces S hij_ne2
    have hlt_sum : ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin n × Fin n)).bipartiteBelow
              (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij)
        < ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, n * (q + 1) := by
      refine sum_lt_sum (fun t ht => ?_) ⟨{i, j}, himem, ?_⟩
      · rw [mem_powersetCard] at ht
        obtain ⟨_, hcard⟩ := ht
        obtain ⟨x, y, hxy, hxyt⟩ := (card_eq_two).mp hcard
        subst hxyt
        rw [bipartiteBelow_eq_pairPlaces S hxy]
        exact card_pairPlaces_le hn hS hxy
      · rw [hbb]; exact hsmall
    -- The right-hand sum is `a.choose 2 * (n*(q+1))`, and the left-hand one equals it too by step
    -- 3. Contradiction.
    have hrw : ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin n × Fin n)).bipartiteBelow
              (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij)
        = a.choose 2 * (n * (q + 1)) :=
      (sum_choose_card_Lset_eq_sum_pairPlaces S).symm.trans
        (sum_choose_Lset_eq_card hn S hS hc)
    have hconst : ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, n * (q + 1)
        = a.choose 2 * (n * (q + 1)) := by
      rw [sum_const_nat (fun _ _ => rfl)]
      have hchoose : #((univ : Finset (Fin a)).powersetCard 2) = a.choose 2 := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [hchoose]
    omega

/-- (b) The formula is exact if and only if there are enough disjoint tables. -/
theorem exact_iff {a n q : ℕ} (ha : 0 < a) (hn : n = q ^ 2 + q + 1) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) ↔
    ∃ T : Fin a → Fin a → Finset (Fin n × Fin n),
      (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l)) ∧
      (∀ i j, i < j → RectFree (T i j)) ∧ ∀ i j, i < j → (T i j).card = n * (q + 1) := by
  constructor
  · intro h
    obtain ⟨S, hS, hc⟩ := h.1
    exact tables_of_block hn S hS hc
  · rintro ⟨T, hdisj, hrect, hcard⟩
    exact exact_layers ha hn T hdisj hrect hcard

/-- (c) So the number of pairs of layers can be at most `q`. -/
theorem choose_le_of_exact {a n q : ℕ} (hq : 0 < q) (hn : n = q ^ 2 + q + 1)
    (h : IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1)))) : a.choose 2 ≤ q := by
  obtain ⟨S, hS, hc⟩ := h.1
  -- Count filled layers place by place.
  set f := fun p => #(Lset S p) with hf_def
  have hsum : ∑ p, f p = Fintype.card (Fin n × Fin n) + a.choose 2 * (n * (q + 1)) := by
    calc ∑ p, f p
        = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) := by rfl
      _ = #S := sum_Lset_card_eq S
      _ = n ^ 2 + a.choose 2 * (n * (q + 1)) := hc
      _ = Fintype.card (Fin n × Fin n) + a.choose 2 * (n * (q + 1)) := by rw [card_places]
  -- The sum of C(f(p),2) is at most the number of pairs times places per pair.
  have hsum2 : ∑ p, (f p).choose 2 ≤ a.choose 2 * (n * (q + 1)) := by
    simpa using sum_choose_Lset_le hn S hS
  -- By `le_card_of_sums`, the number of extra cells is at most n².
  have hbound : a.choose 2 * (n * (q + 1)) ≤ Fintype.card (Fin n × Fin n) :=
    le_card_of_sums f _ hsum hsum2
  -- So C(a,2) * n(q+1) ≤ n², i.e. C(a,2)(q+1) ≤ n = q²+q+1.
  have hn0 : 0 < n := by rw [hn]; omega
  have hcancel : a.choose 2 * (q + 1) ≤ q ^ 2 + q + 1 := by
    have h1 : a.choose 2 * (n * (q + 1)) = n * (a.choose 2 * (q + 1)) := by ring
    rw [h1] at hbound
    have h2 : Fintype.card (Fin n × Fin n) = n ^ 2 := card_places
    rw [h2, pow_two] at hbound
    have hle' : a.choose 2 * (q + 1) ≤ n := Nat.le_of_mul_le_mul_left hbound hn0
    rw [← hn]
    exact hle'
  -- If C(a,2) ≥ q+1 then C(a,2)(q+1) ≥ (q+1)² = q²+2q+1 > q²+q+1. Contradiction.
  by_contra hc
  have hge : a.choose 2 ≥ q + 1 := by omega
  have hbig : (q + 1) * (q + 1) ≤ a.choose 2 * (q + 1) := Nat.mul_le_mul_right _ hge
  have hgt : q ^ 2 + q + 1 < (q + 1) * (q + 1) := by nlinarith
  omega

end PlaneBox
