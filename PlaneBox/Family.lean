import PlaneBox.Thicker

/-!
# From a list of disjoint tables to exact numbers
-/

namespace PlaneBox

/-- The number of the pair (i, j), i < j. -/
def pairIdx (i j : ℕ) : ℕ := j.choose 2 + i

theorem pairIdx_lt {i j a : ℕ} (hij : i < j) (hj : j < a) : pairIdx i j < a.choose 2 := by
  dsimp only [pairIdx]
  have h1 : j.choose 2 + i < (j + 1).choose 2 := by
    have hlt : j.choose 2 + i < j.choose 2 + j := Nat.add_lt_add_left hij (j.choose 2)
    have heq : (j + 1).choose 2 = j.choose 2 + j := by
      simp [Nat.choose_succ_succ]
      omega
    simpa [heq] using hlt
  have h2 : (j + 1).choose 2 ≤ a.choose 2 := by
    simpa using Nat.choose_le_choose 2 (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le h1 h2

theorem pairIdx_inj {i j k l : ℕ} (hij : i < j) (hkl : k < l) (h : pairIdx i j = pairIdx k l) :
    i = k ∧ j = l := by
  dsimp only [pairIdx] at h
  have h_jl : ¬ j < l := by
    intro hjl
    have h1 : j.choose 2 + i < (j + 1).choose 2 := by
      have hlt : j.choose 2 + i < j.choose 2 + j := Nat.add_lt_add_left hij (j.choose 2)
      have heq : (j + 1).choose 2 = j.choose 2 + j := by
        simp [Nat.choose_succ_succ]
        omega
      simpa [heq] using hlt
    have h2 : (j + 1).choose 2 ≤ l.choose 2 := by
      simpa using Nat.choose_le_choose 2 (Nat.succ_le_of_lt hjl)
    have h3 : j.choose 2 + i < l.choose 2 := lt_of_lt_of_le h1 h2
    have h4 : l.choose 2 ≤ l.choose 2 + k := Nat.le_add_right (l.choose 2) k
    have h5 : j.choose 2 + i < l.choose 2 + k := lt_of_lt_of_le h3 h4
    rw [← h] at h5
    exact lt_irrefl _ h5
  have h_lj : ¬ l < j := by
    intro hlj
    have h1 : l.choose 2 + k < (l + 1).choose 2 := by
      have hlt : l.choose 2 + k < l.choose 2 + l := Nat.add_lt_add_left hkl (l.choose 2)
      have heq : (l + 1).choose 2 = l.choose 2 + l := by
        simp [Nat.choose_succ_succ]
        omega
      simpa [heq] using hlt
    have h2 : (l + 1).choose 2 ≤ j.choose 2 := by
      simpa using Nat.choose_le_choose 2 (Nat.succ_le_of_lt hlj)
    have h3 : l.choose 2 + k < j.choose 2 := lt_of_lt_of_le h1 h2
    have h4 : j.choose 2 ≤ j.choose 2 + i := Nat.le_add_right (j.choose 2) i
    have h5 : l.choose 2 + k < j.choose 2 + i := lt_of_lt_of_le h3 h4
    rw [← h] at h5
    exact lt_irrefl _ h5
  have hjl : j ≤ l := by
    by_contra hn
    have hlj : l < j := Nat.lt_of_not_ge hn
    exact h_lj hlj
  have hlj : l ≤ j := by
    by_contra hn
    have hjl : j < l := Nat.lt_of_not_ge hn
    exact h_jl hjl
  have heq : j = l := Nat.le_antisymm hjl hlj
  constructor
  · subst heq
    omega
  · exact heq

/-- A list with one thing for each pair can be written as a table D i j. -/
theorem pairs_of_family {α : Type} [Inhabited α] {a : ℕ} (X : Fin (a.choose 2) → α) :
    ∃ D : Fin a → Fin a → α, (∀ i j, i < j → ∃ m, D i j = X m) ∧
      ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → ∃ m m', m ≠ m' ∧ D i j = X m ∧ D k l = X m' := by
  let D : (Fin a) → (Fin a) → α := fun i j =>
    if h : i.val < j.val then X ⟨pairIdx i.val j.val, pairIdx_lt h j.isLt⟩ else default
  refine ⟨D, ?_, ?_⟩
  · intro i j h
    refine ⟨⟨pairIdx i.val j.val, pairIdx_lt h j.isLt⟩, ?_⟩
    unfold D
    split_ifs with h'
    · exact congrArg X (Fin.ext rfl)
    · contradiction
  · intro i j k l hij hkl hdiff
    set m : Fin (a.choose 2) := ⟨pairIdx i.val j.val, pairIdx_lt hij j.isLt⟩
    set m' : Fin (a.choose 2) := ⟨pairIdx k.val l.val, pairIdx_lt hkl l.isLt⟩
    refine ⟨m, m', ?_, ?_, ?_⟩
    · intro h_eq
      have hval : pairIdx i.val j.val = pairIdx k.val l.val := by simpa [m, m'] using congrArg Fin.val h_eq
      have h_pair : i.val = k.val ∧ j.val = l.val := pairIdx_inj hij hkl hval
      exact hdiff (Prod.ext (Fin.ext h_pair.1) (Fin.ext h_pair.2))
    · unfold D
      split_ifs with h''
      · exact congrArg X (Fin.ext rfl)
      · contradiction
    · unfold D
      split_ifs with h'''
      · exact congrArg X (Fin.ext rfl)
      · contradiction

/-- A list of `m` disjoint tables of the largest size is enough for `a` layers with
`C(a,2) ≤ m`. -/
theorem exact_of_tables {a n q m : ℕ} (ha : 0 < a) (hn : n = q ^ 2 + q + 1) (hm : a.choose 2 ≤ m)
    (T : Fin m → Finset (Fin n × Fin n)) (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hR : ∀ i, RectFree (T i)) (hc : ∀ i, (T i).card = n * (q + 1)) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) := by
  have hle : a.choose 2 ≤ m := hm
  obtain ⟨D, hd, hp⟩ := pairs_of_family (α := Finset (Fin n × Fin n))
    (fun i => T (Fin.castLE hle i))
  refine exact_layers ha hn D ?_ ?_ ?_
  · intro i j k l hij hkl hne
    obtain ⟨p, q, hpq, hdij, hdks⟩ := hp i j k l hij hkl hne
    have hcast : Fin.castLE hle p ≠ Fin.castLE hle q := by
      intro h; exact hpq (Fin.castLE_injective hle h)
    rw [hdij, hdks]
    exact hT _ _ hcast
  · intro i j hij
    obtain ⟨p, hpq⟩ := hd i j hij
    rw [hpq]
    exact hR _
  · intro i j hij
    obtain ⟨p, hpq⟩ := hd i j hij
    rw [hpq]
    exact hc _

/-- The same for a list of sets of numbers modulo `n`. -/
theorem exact_of_sets {a n q m : ℕ} [NeZero n] (ha : 0 < a) (hn : n = q ^ 2 + q + 1)
    (hm : a.choose 2 ≤ m) (D : Fin m → Finset (ZMod n))
    (hT : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hD : ∀ i, DistinctDiffs (D i))
    (hc : ∀ i, (D i).card = q + 1) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) := by
  obtain ⟨E, hE, hp⟩ := pairs_of_family (α := Finset (ZMod n))
    (fun i => D (Fin.castLE hm i))
  refine exact_layers_of_sets ha hn E ?_ ?_ ?_
  · intro i j k l hij hkl hne
    obtain ⟨p, q, hpq, hEij, hEks⟩ := hp i j k l hij hkl hne
    have hcast : Fin.castLE hm p ≠ Fin.castLE hm q := by
      intro h; exact hpq (Fin.castLE_injective hm h)
    rw [hEij, hEks]
    exact hT _ _ hcast
  · intro i j hij
    obtain ⟨p, hpq⟩ := hE i j hij
    rw [hpq]
    exact hD _
  · intro i j hij
    obtain ⟨p, hpq⟩ := hE i j hij
    rw [hpq]
    exact hc _

end PlaneBox
