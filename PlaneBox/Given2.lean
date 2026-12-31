import PlaneBox.Given

/-!
# Small lemmas for the end of the proof

Proved by Floyd and Bonnie, checked by Claude.
-/

namespace PlaneBox.Facts

/-- 2 has an inverse modulo n. -/
theorem two_unit {n q : ℕ} (hn : n = q ^ 2 + q + 1) : IsUnit ((2 : ℕ) : ZMod n) := by
  rw [hn]
  rw [ZMod.isUnit_iff_coprime]
  rw [Nat.coprime_two_left]
  have h : Even (q * (q + 1)) := Nat.even_mul_succ_self q
  rcases h with ⟨m, hm⟩
  have : q ^ 2 + q = q * (q + 1) := by ring
  rw [this, hm]
  simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  <;> norm_num

/-- 5 has an inverse modulo n when q is a power of 2. -/
theorem five_unit {n q k : ℕ} (hn : n = q ^ 2 + q + 1) (hq : q = 2 ^ k) :
    IsUnit ((5 : ℕ) : ZMod n) := by
  rw [hn]
  rw [ZMod.isUnit_iff_coprime]
  have h5 : Nat.Prime 5 := by decide
  rw [h5.coprime_iff_not_dvd]
  intro h
  have hq5 : q % 5 < 5 := Nat.mod_lt q (by decide)
  have : q % 5 = 0 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
  rcases this with (h0 | h1 | h2 | h3 | h4)
  all_goals simp_all [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero]
  <;> (try decide) <;> (try omega)

/-- The same as `numbers_odd`, in the form that is needed later. -/
theorem hnum_odd (q : ℕ) (hq : 9 ≤ q) (a b : ℝ)
    (ha : (q : ℝ) ^ 2 + q ≤ ((2 : ℕ) : ℝ) * a + ((2 : ℕ) : ℝ) * q)
    (hb : (q : ℝ) ^ 2 + q ≤ ((4 : ℕ) : ℝ) * b + ((4 : ℕ) : ℝ) * q) :
    4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b) := by
  push_cast at ha hb
  have ha' : (q:ℝ)^2 - q ≤ 2 * a := by linarith
  have hb' : (q:ℝ)^2 - 3*q ≤ 4 * b := by linarith
  exact numbers_odd (q:ℝ) a b (mod_cast hq) ha' hb'

/-- The same as `numbers_even`, in the form that is needed later. -/
theorem hnum_even (q : ℕ) (hq : 32 ≤ q) (a b : ℝ)
    (ha : (q : ℝ) ^ 2 + q ≤ ((5 : ℕ) : ℝ) * a + ((5 : ℕ) : ℝ) * q)
    (hb : (q : ℝ) ^ 2 + q ≤ ((10 : ℕ) : ℝ) * b + ((10 : ℕ) : ℝ) * q) :
    4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b) := by
  push_cast at ha hb
  have ha' : (q:ℝ)^2 - 4*q ≤ 5 * a := by linarith
  have hb' : (q:ℝ)^2 - 9*q ≤ 10 * b := by linarith
  exact numbers_even (q:ℝ) a b (mod_cast hq) ha' hb'

/-- The prime powers from 5 on: four small ones, the odd ones, the big powers of 2. -/
theorem prime_power_cases {q : ℕ} (hq : IsPrimePow q) (h5 : 5 ≤ q) :
    q = 5 ∨ q = 7 ∨ q = 8 ∨ q = 16 ∨ (Odd q ∧ 9 ≤ q) ∨ (∃ k, q = 2 ^ k ∧ 32 ≤ q) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  by_cases hp2 : p = 2
  · -- p = 2, q = 2^k
    subst hp2
    have hk5 : 5 ≤ 2 ^ k := by simpa using h5
    by_cases hk4 : k ≤ 4
    · -- k ≤ 4, 2^k ≥ 5 ⇒ k = 3 or 4
      by_cases hk4 : k = 4
      · -- k = 4, q = 16 — fourth disjunct
        subst hk4
        refine Or.inr (Or.inr (Or.inr (Or.inl ?_))) <;> norm_num
      · -- k < 4 and 2^k ≥ 5 ⇒ k = 3
        have : k < 4 := by omega
        have k3 : k = 3 := by
          have : k ≤ 3 := by omega
          by_cases kh : k ≤ 2
          · interval_cases k <;> norm_num at hk5
          · omega
        subst k3
        refine Or.inr (Or.inr (Or.inl ?_)) <;> norm_num
    · -- k ≥ 5
      have h5k : 5 ≤ k := by omega
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      refine ⟨k, rfl, ?_⟩
      exact Nat.pow_le_pow_right (by norm_num : 2 > 0) h5k
  · -- p ≠ 2, p is odd, p^k is odd
    have hpodd : Odd p := Nat.Prime.odd_of_ne_two hp hp2
    have powerodd : Odd (p ^ k) := Odd.pow hpodd
    by_cases hbig : p ^ k ≥ 9
    · -- fifth disjunct
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      exact ⟨powerodd, hbig⟩
    · -- 5 ≤ p^k ≤ 8, odd p ⇒ only 5 or 7 possible
      have hl5 : 5 ≤ p ^ k := by simpa [hk] using h5
      have hu8 : p ^ k ≤ 8 := by omega
      have : p ^ k = 5 ∨ p ^ k = 6 ∨ p ^ k = 7 ∨ p ^ k = 8 := by omega
      rcases powerodd with ⟨m, hm⟩
      rcases this with (h | h | h | h)
      · -- =5
        rw [show (p ^ k = 5) from h]
        refine Or.inl ?_
        norm_num
      · -- =6
        rw [h] at hm; norm_num at hm; omega
      · -- =7
        rw [show (p ^ k = 7) from h]
        refine Or.inr (Or.inl ?_)
        norm_num
      · -- =8
        rw [h] at hm; norm_num at hm; omega

/-- From F to the larger field K. -/
theorem ne_in_K {F K : Type*} [Field F] [Field K] [Algebra F K] (m : ℕ) (h : (m : F) ≠ 0) :
    (m : K) ≠ 0 := by
  rw [← map_natCast (algebraMap F K) m]
  exact (map_ne_zero (algebraMap F K)).mpr h

/-- Only F: an odd number of elements. -/
theorem two_ne_in_F {F : Type*} [Field F] [Fintype F] (ho : Odd (Fintype.card F)) :
    ((2 : ℕ) : F) ≠ 0 := by
  intro h
  obtain ⟨r, hr⟩ := ho
  have h0 := Nat.cast_card_eq_zero F
  rw [hr] at h0
  push_cast at h0 h
  rw [h] at h0
  simp at h0

/-- Only F: 2 ^ k elements. -/
theorem two_eq_in_F {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : Fintype.card F = 2 ^ k) :
    (2 : F) = 0 := by
  have h0 := Nat.cast_card_eq_zero F
  rw [hk] at h0
  push_cast at h0
  by_contra hn
  exact (pow_ne_zero k hn) h0

/-- Only F: if 2 = 0, then 5 = 1. -/
theorem five_ne_in_F {F : Type*} [Field F] (h2 : (2 : F) = 0) : ((5 : ℕ) : F) ≠ 0 := by
  have h5 : ((5 : ℕ) : F) = 1 := by
    push_cast
    linear_combination 2 * h2
  exact (h5 ▸ (one_ne_zero : (1 : F) ≠ 0))

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] {q : ℕ}

/-- If the number of elements of F is odd, 2 is not 0 in K. -/
theorem two_ne_zero_of_odd (hq : Fintype.card F = q) (ho : Odd q) : ((2 : ℕ) : K) ≠ 0 :=
  ne_in_K (F := F) 2 (two_ne_in_F (hq ▸ ho))

/-- If the number of elements of F is a power of 2, then 2 is 0 in F. -/
theorem two_eq_zero_of_pow {k : ℕ} (hq : Fintype.card F = q) (hk : q = 2 ^ k) : (2 : F) = 0 :=
  two_eq_in_F (hq.trans hk)

/-- If the number of elements of F is a power of 2, then 5 is not 0 in K. -/
theorem five_ne_zero_of_pow {k : ℕ} (hq : Fintype.card F = q) (hk : q = 2 ^ k) :
    ((5 : ℕ) : K) ≠ 0 :=
  ne_in_K (F := F) 5 (five_ne_in_F (two_eq_zero_of_pow hq hk))

end

end PlaneBox.Facts
