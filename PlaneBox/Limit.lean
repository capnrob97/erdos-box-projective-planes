import PlaneBox.Defs

/-! # Counting lemmas for the limit on the number of layers, proved by Bugsy. -/

namespace PlaneBox


/-- For n ≥ 3 we have n < 1 + n.choose 2. -/
private theorem aux (n : ℕ) (h3 : 3 ≤ n) : n < 1 + n.choose 2 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 3 + k := Nat.exists_eq_add_of_le h3
  subst hk
  induction k with
  | zero => decide
  | succ k ih =>
    have hrec : (3 + k + 1).choose 2 = (3 + k).choose 1 + (3 + k).choose 2 :=
      Nat.choose_succ_succ (3 + k) 1
    have key : 3 + (k + 1) = 3 + k + 1 := by omega
    rw [key, hrec, Nat.choose_one_right]
    omega

/-- Every natural number satisfies n ≤ 1 + n.choose 2. -/
private theorem le_one_add_choose_two (n : ℕ) : n ≤ 1 + n.choose 2 := by
  by_cases h : n ≤ 2
  · interval_cases n <;> decide
  · exact le_of_lt (aux n (by omega))

/-- If h is exactly one more than its number of pairs, then h is 1 or 2. -/
private theorem eq_one_or_two (h : ℕ) (e : h = 1 + h.choose 2) : h = 1 ∨ h = 2 := by
  by_cases hc : h ≤ 2
  · interval_cases h
    · exact absurd e (by decide)
    · left; rfl
    · right; rfl
  · have contra : h < 1 + h.choose 2 := aux h (by omega)
    omega

/-- Numbers that are at most 1 + (their number of pairs), with equality in the sums: equality everywhere. -/
private theorem eq_of_sum_eq {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (e : ∑ i, f i = ∑ i, (1 + (f i).choose 2)) (i : ι) : f i = 1 ∨ f i = 2 := by
  have hle : ∀ j, f j ≤ 1 + (f j).choose 2 := fun j => le_one_add_choose_two (f j)
  by_cases h : f i = 1 ∨ f i = 2
  · exact h
  · exfalso
    have hlt : f i < 1 + (f i).choose 2 :=
      lt_of_le_of_ne (hle i) (fun hq => h (eq_one_or_two (f i) hq))
    have H : ∑ j, f j < ∑ j, (1 + (f j).choose 2) :=
      Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hlt⟩
    exact absurd e (ne_of_lt H)

/-- If the numbers h i have the sum `card ι + N`, but their pairs are at most `N` in total,
then every h i is 1 or 2. -/
theorem one_or_two_of_sums {ι : Type*} [Fintype ι] (h : ι → ℕ) (N : ℕ)
    (h1 : ∑ i, h i = Fintype.card ι + N) (h2 : ∑ i, (h i).choose 2 ≤ N) :
    ∀ i, h i = 1 ∨ h i = 2 := by
  have key : ∑ i, h i = ∑ i, (1 + (h i).choose 2) := by
    have A : ∑ i, (1 + (h i).choose 2) = Fintype.card ι + ∑ i, (h i).choose 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Nat.mul_one]
      rfl
    have ge : ∑ i, (1 + (h i).choose 2) ≤ ∑ i, h i := by
      rw [A]
      omega
    have le : ∑ i, h i ≤ ∑ i, (1 + (h i).choose 2) :=
      Finset.sum_le_sum (fun i _ => le_one_add_choose_two (h i))
    exact Nat.le_antisymm le ge
  intro i
  exact eq_of_sum_eq h key i

/-- And then `N` is at most the number of places. -/
theorem le_card_of_sums {ι : Type*} [Fintype ι] (h : ι → ℕ) (N : ℕ)
    (h1 : ∑ i, h i = Fintype.card ι + N) (h2 : ∑ i, (h i).choose 2 ≤ N) :
    N ≤ Fintype.card ι := by
  have hd : ∀ i, h i ≤ 2 := by
    intro i
    rcases one_or_two_of_sums h N h1 h2 i with (e | e) <;> omega
  have hsum : Fintype.card ι + N ≤ 2 * Fintype.card ι := by
    rw [← h1]
    calc ∑ i, h i ≤ ∑ i : ι, (2 : ℕ) := Finset.sum_le_sum (fun i _ => hd i)
      _ = 2 * Fintype.card ι := by
        rw [Finset.sum_const_nat (m := 2) (fun _ _ => rfl), Nat.mul_comm]
        rfl
  omega

end PlaneBox
