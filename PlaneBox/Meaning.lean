import PlaneBox.Many

/-!
# What the main theorem says
-/

namespace PlaneBox

/-- For every number of layers the formula is exact for infinitely many sizes. -/
theorem infinitely_many {a : ℕ} (ha : 0 < a) (N : ℕ) :
    ∃ q, N ≤ q ∧ q.Prime ∧ IsGreatest (Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) := by
  obtain ⟨q, hpq, hpp⟩ := Nat.exists_infinite_primes (max N (a.choose 2))
  refine ⟨q, le_trans (le_max_left _ _) hpq, hpp, ?_⟩
  rw [many_layers ha hpp.isPrimePow]
  exact le_trans (le_max_right _ _) hpq

/-- For every number of layers the formula is wrong for only finitely many prime powers. -/
theorem finitely_many_exceptions {a : ℕ} (ha : 0 < a) :
    {q : ℕ | IsPrimePow q ∧ ¬ IsGreatest (Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1)))}.Finite := by
  refine (Set.finite_lt_nat (a.choose 2)).subset ?_
  rintro q ⟨hq1, hq2⟩
  rw [many_layers ha hq1] at hq2
  exact Nat.lt_of_not_ge hq2

/-- For every prime power there is a largest number of layers for which the formula is exact:
it is exact for `a` layers exactly when `a * (a - 1) ≤ 2 * q`. -/
theorem exact_iff_mul {a q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) :
    IsGreatest (Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) ↔
    a * (a - 1) ≤ 2 * q := by
  rw [many_layers ha hq]
  have hdvd : 2 ∣ a * (a - 1) :=
    Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_pred_self a))
  have key : 2 * (a.choose 2) = a * (a - 1) := by
    rw [Nat.choose_two_right, mul_comm]
    exact Nat.div_mul_cancel hdvd
  rw [← key]
  constructor
  · intro h; exact Nat.mul_le_mul_left 2 h
  · intro h; exact Nat.le_of_mul_le_mul_left h (by decide)

end PlaneBox
