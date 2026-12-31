import PlaneBox.Stage2

/-!
# How often t + m k and t - m k are in the Singer set

Proved by Floyd and Bonnie, checked by Claude.
-/

namespace PlaneBox.Counts

section
open Polynomial

/-- A polynomial of degree at most m q has few zeros: if they come in groups of q - 1, there are at most m groups. -/
theorem zero_groups {K : Type*} [Field K] (P : K[X]) (hP : P ≠ 0) (m q N : ℕ) (hq : m + 1 < q)
    (hd : P.natDegree ≤ m * q) (S : Finset K) (hS : ∀ y ∈ S, P.eval y = 0)
    (hc : S.card = N * (q - 1)) : N ≤ m := by
  have h_card : S.card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    have hx' : x ∈ S := by simpa using hx
    rw [Polynomial.mem_roots hP]
    simpa [Polynomial.IsRoot] using hS x hx'
  have h1 : N * (q - 1) ≤ m * q := by
    rw [← hc]
    exact le_trans h_card hd
  by_contra hN
  have hN' : m + 1 ≤ N := by
    omega
  have h2 : (m + 1) * (q - 1) ≤ N * (q - 1) := Nat.mul_le_mul_right (q - 1) hN'
  have h3 : (m + 1) * (q - 1) ≤ m * q := le_trans h2 h1
  have h_contra : m * q < (m + 1) * (q - 1) := by
    have hq1 : q = q - 1 + 1 := by omega
    have hm : m < q - 1 := by omega
    calc m * q = m * (q - 1) + m := by rw [hq1, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_right (q - 1) 1]
      _ < m * (q - 1) + (q - 1) := Nat.add_lt_add_left hm (m * (q - 1))
      _ = (m + 1) * (q - 1) := by rw [Nat.add_mul, Nat.one_mul]
  exact (lt_irrefl ((m + 1) * (q - 1))) (lt_of_le_of_lt h3 h_contra)

/-- The coefficient of X^k in (1 + X^k)^m is m. -/
theorem pos_inner {K : Type*} [Field K] (m k : ℕ) (hk : 1 ≤ k) :
    ((1 + X ^ k : K[X]) ^ m).coeff k = m := by
  have hk0 : k ≠ 0 := by omega
  induction m with
  | zero =>
    simp_all [coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add]
    rw [coeff_add]
    have h0 : ((1 + X ^ k : K[X]) ^ m * 1).coeff k = ((1 + X ^ k) ^ m).coeff k := by
      rw [mul_one]
    rw [h0, ih]
    have h2 : (((1 + X ^ k : K[X]) ^ m) * X ^ k).coeff k = ((1 + X ^ k : K[X]) ^ m).coeff 0 := by
      rw [← mul_comm, coeff_X_pow_mul']
      simp
    rw [h2]
    have h1 : ((1 + X ^ k : K[X]) ^ m).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [hk0, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, one_pow]
    rw [h1]
    simp [Nat.cast_succ]

/-- The third part, with q = k + 1: the coefficient of X^(m + k) is m c. -/
theorem pos_third {K : Type*} [Field K] (c : K) (m k : ℕ) (hk : 1 ≤ k) :
    (C c * (X + X ^ (k + 1)) ^ m : K[X]).coeff (m + k) = m * c := by
  have h_factor : (X + X ^ (k + 1) : K[X]) = X * (1 + X ^ k) := by ring
  rw [h_factor, mul_pow]
  rw [coeff_C_mul]
  have h_coeff : ((X ^ m : K[X]) * ((1 + X ^ k : K[X]) ^ m)).coeff (m + k) =
      ((1 + X ^ k) ^ m).coeff k := by
    rw [coeff_X_pow_mul']
    simp
  rw [h_coeff]
  rw [pos_inner m k hk]
  rw [mul_comm]

/-- The coefficient of X^(m + k) in the whole polynomial. -/
theorem pos_coeff {K : Type*} [Field K] (a b c : K) (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (C a * X ^ m + C b * X ^ (m * (k + 1)) + C c * (X + X ^ (k + 1)) ^ m : K[X]).coeff (m + k) = m * c := by
  -- Group as (t1 + t2) + t3
  have h_group : (C a * X ^ m + C b * X ^ (m * (k + 1)) + C c * (X + X ^ (k + 1)) ^ m : K[X]) =
      (C a * X ^ m + C b * X ^ (m * (k + 1)) : K[X]) + (C c * (X + X ^ (k + 1)) ^ m : K[X]) := by
    ring
  rw [h_group]
  rw [coeff_add]
  rw [coeff_add]
  -- Now: (C a * X^m).coeff(m+k) + (C b * X^(m*(k+1))).coeff(m+k) + (C c * ...).coeff(m+k) = m*c
  -- Term 1: use coeff_C_mul_X_pow which gives if m+k=m then a else 0
  rw [coeff_C_mul_X_pow a m (m + k)]
  -- Need to eliminate the if by showing m+k ≠ m. But we need hk ≥ 1
  have h_mk_ne_m : m + k ≠ m := by omega
  rw [if_neg h_mk_ne_m]
  -- Term 2: same pattern
  rw [coeff_C_mul_X_pow b (m * (k + 1)) (m + k)]
  have h_mk_ne_mk : m + k ≠ m * (k + 1) := by nlinarith
  rw [if_neg h_mk_ne_mk]
  simp only [zero_add, add_zero]
  -- Term 3: (C c * ...).coeff(m+k) = m*c
  have hT : (C c * (X + X ^ (k + 1)) ^ m : K[X]).coeff (m + k) = m * c :=
    pos_third c m k hk
  exact hT

/-- Helper: deg(p^n) ≤ n * D when deg(p) ≤ D -/
lemma pow_natDegree_le {K : Type*} [Field K] (p : Polynomial K) (n D : ℕ) (hp : p.natDegree ≤ D) :
    (p ^ n).natDegree ≤ n * D :=
  Polynomial.natDegree_pow_le_of_le n hp

/-- The degree is at most m*(k+1). -/
theorem pos_degree {K : Type*} [Field K] (a b c : K) (m k : ℕ) (hk : 1 ≤ k) :
    (C a * X ^ m + C b * X ^ (m * (k + 1)) + C c * (X + X ^ (k + 1)) ^ m : K[X]).natDegree ≤ m * (k + 1) := by
  have h_deg : (X + X ^ (k + 1) : K[X]).natDegree ≤ k + 1 := by
    calc
      _ ≤ max (X : K[X]).natDegree (X ^ (k + 1)).natDegree := by apply Polynomial.natDegree_add_le
      _ = max 1 (k + 1) := by simp [natDegree_X]
      _ = k + 1 := by simp
  have h_pow : ((X + X ^ (k + 1)) ^ m : K[X]).natDegree ≤ m * (k + 1) :=
    pow_natDegree_le (X + X ^ (k + 1)) m (k + 1) h_deg
  have h1 : (C a * X ^ m : K[X]).natDegree ≤ m * (k + 1) := by
    calc
      _ ≤ (X ^ m).natDegree := by apply Polynomial.natDegree_C_mul_le a (X ^ m)
      _ = m := by simp
      _ ≤ m * (k + 1) := by nlinarith
  have h2 : (C b * X ^ (m * (k + 1)) : K[X]).natDegree ≤ m * (k + 1) := by
    calc
      _ ≤ (X ^ (m * (k + 1))).natDegree := by apply Polynomial.natDegree_C_mul_le b _
      _ = m * (k + 1) := by simp
  have h3 : (C c * (X + X ^ (k + 1)) ^ m : K[X]).natDegree ≤ m * (k + 1) := by
    calc
      _ ≤ ((X + X ^ (k + 1)) ^ m).natDegree := by apply Polynomial.natDegree_C_mul_le c _
      _ ≤ m * (k + 1) := h_pow
  have h12 : (C a * X ^ m + C b * X ^ (m * (k + 1)) : K[X]).natDegree ≤ m * (k + 1) := by
    apply Polynomial.natDegree_add_le_of_degree_le h1 h2
  apply Polynomial.natDegree_add_le_of_degree_le h12 h3

/-- First part, with q = k + 1. -/
theorem neg_first {K : Type*} [Field K] (a : K) (m k : ℕ) :
    (C a * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m : K[X]) = X ^ ((k + 2) * m) * (C a * (1 + X ^ k) ^ m) := by
  have h : (X ^ (k + 1) * (X + X ^ (k + 1)) : K[X]) = X ^ (k + 2) * (1 + X ^ k) := by ring
  rw [h, mul_pow, pow_mul]
  ring

/-- Middle part, with q = k + 1. -/
theorem neg_mid {K : Type*} [Field K] (b : K) (m k : ℕ) :
    (C b * (X * (X + X ^ (k + 1))) ^ m : K[X]) = X ^ (2 * m) * (C b * (1 + X ^ k) ^ m) := by
  have h : (X * (X + X ^ (k + 1)) : K[X]) = X ^ 2 * (1 + X ^ k) := by ring
  rw [h, mul_pow, pow_mul]
  ring

/-- The coefficient of X^(2 m) is b. -/
theorem neg_coeff {K : Type*} [Field K] (a b c : K) (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (C a * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m + C b * (X * (X + X ^ (k + 1))) ^ m
      + C c * (X ^ (k + 2)) ^ m : K[X]).coeff (2 * m) = b := by
  rw [neg_first a m k, neg_mid b m k]
  rw [coeff_add, coeff_add]
  have hlt : 2 * m < (k + 2) * m := by nlinarith
  have h1 : (X ^ ((k + 2) * m) * (C a * (1 + X ^ k) ^ m)).coeff (2 * m) = 0 := by
    rw [coeff_X_pow_mul']
    simp [hlt]
  have h2 : (X ^ (2 * m) * (C b * (1 + X ^ k) ^ m)).coeff (2 * m) = b := by
    rw [coeff_X_pow_mul']
    simp
    rw [coeff_zero_eq_eval_zero]
    simp
    have h0k : (0 : K) ^ k = 0 := zero_pow (by omega)
    simp [h0k]
  have h3 : (C c * (X ^ (k + 2)) ^ m).coeff (2 * m) = 0 := by
    rw [← pow_mul, coeff_C_mul_X_pow]
    rw [if_neg (fun h => Nat.lt_irrefl _ (h.symm ▸ hlt))]
  simp [h1, h2, h3]

/-- The degree is at most 2 m q. -/
theorem neg_degree {K : Type*} [Field K] (a b c : K) (m k : ℕ) (hk : 1 ≤ k) :
    (C a * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m + C b * (X * (X + X ^ (k + 1))) ^ m
      + C c * (X ^ (k + 2)) ^ m : K[X]).natDegree ≤ 2 * m * (k + 1) := by
  have hB : (X + X ^ (k + 1) : K[X]).natDegree ≤ k + 1 :=
    natDegree_add_le_of_degree_le (by simp [Polynomial.natDegree_X]) (by simp)
  have hIp : (X ^ (k + 1) * (X + X ^ (k + 1)) : K[X]).natDegree ≤ (k + 1) + (k + 1) :=
    natDegree_mul_le_of_le (by simp) hB
  have hp : (C a * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m).natDegree ≤ 2 * m * (k + 1) := by
    calc
      _ ≤ ((X ^ (k + 1) * (X + X ^ (k + 1))) ^ m).natDegree := natDegree_C_mul_le a _
      _ ≤ m * ((k + 1) + (k + 1)) := natDegree_pow_le_of_le m hIp
      _ = 2 * m * (k + 1) := by ring
  have hIq : (X * (X + X ^ (k + 1)) : K[X]).natDegree ≤ 1 + (k + 1) :=
    natDegree_mul_le_of_le (by simp [Polynomial.natDegree_X]) hB
  have hq : (C b * (X * (X + X ^ (k + 1))) ^ m).natDegree ≤ 2 * m * (k + 1) := by
    calc
      _ ≤ ((X * (X + X ^ (k + 1))) ^ m).natDegree := natDegree_C_mul_le b _
      _ ≤ m * (1 + (k + 1)) := natDegree_pow_le_of_le m hIq
      _ ≤ 2 * m * (k + 1) := by nlinarith
  have hr : (C c * (X ^ (k + 2)) ^ m).natDegree ≤ 2 * m * (k + 1) := by
    calc
      _ ≤ ((X ^ (k + 2)) ^ m).natDegree := natDegree_C_mul_le c _
      _ ≤ m * (k + 2) := natDegree_pow_le_of_le m (by simp)
      _ ≤ 2 * m * (k + 1) := by nlinarith
  have hpq : (C a * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m + C b * (X * (X + X ^ (k + 1))) ^ m).natDegree ≤ 2 * m * (k + 1) :=
    natDegree_add_le_of_degree_le hp hq
  exact natDegree_add_le_of_degree_le hpq hr

/-- In degree 3 over a field F with q elements, the trace of x is x + x^q + x^(q^2). -/
theorem trace_sum {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (x : K) :
    algebraMap F K (Algebra.trace F K x) = x + x ^ q + x ^ (q ^ 2) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow F K x, h3]
  simp [Nat.card_eq_fintype_card, hq, Finset.sum_range_succ, pow_zero, pow_one]

/-- From `trace_sum` and `hy : trace y = 0`, we get `y^(q^2) = -(y + y^q)`. -/
lemma pow_q_sq {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (y : K) (hy : Algebra.trace F K y = 0) :
    y ^ (q ^ 2) = -(y + y ^ q) := by
  have h : (y + y ^ q) + y ^ (q ^ 2) = 0 := by
    rw [← trace_sum hq h3 y]
    simp [hy]
  symm
  rw [← add_eq_zero_iff_neg_eq]
  exact h

/-- For y with trace 0, the trace of c y^m is a polynomial in y. -/
theorem trace_pos {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (c y : K) (m : ℕ)
    (hy : Algebra.trace F K y = 0) :
    algebraMap F K (Algebra.trace F K (c * y ^ m))
      = (C c * X ^ m + C (c ^ q) * X ^ (m * q) + C ((-1) ^ m * c ^ (q ^ 2)) * (X + X ^ q) ^ m : K[X]).eval y := by
  have hpow := pow_q_sq hq h3 y hy
  rw [trace_sum hq h3 (c * y ^ m)]
  have hL1 : (c * y ^ m : K) ^ q = c ^ q * y ^ (m * q) := by
    rw [mul_pow, ← pow_mul]
  have hL2 : (c * y ^ m : K) ^ (q ^ 2) = c ^ (q ^ 2) * y ^ (m * q ^ 2) := by
    rw [mul_pow, ← pow_mul]
  rw [hL1, hL2]
  have hY : y ^ (m * q ^ 2) = (y ^ (q ^ 2)) ^ m := by
    rw [Nat.mul_comm, pow_mul]
  rw [hY, hpow, neg_pow]
  have hR : (C c * X ^ m + C (c ^ q) * X ^ (m * q) + C ((-1) ^ m * c ^ (q ^ 2)) * (X + X ^ q) ^ m : K[X]).eval y
      = c * y ^ m + c ^ q * y ^ (m * q) + (-1) ^ m * c ^ (q ^ 2) * (y + y ^ q) ^ m := by
    simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hR]
  ring

/-- Cancel one factor inside a power. -/
theorem cancel_pow {K : Type*} [Field K] (a b : K) (m : ℕ) (ha : a ≠ 0) :
    a⁻¹ ^ m * (a * b) ^ m = b ^ m := by
  rw [← mul_pow, inv_mul_cancel_left₀ ha]

/-- The algebra behind trace_neg: u stands for y^q and v for y^(q^2). -/
theorem neg_algebra {K : Type*} [Field K] (c d e y u v : K) (m : ℕ) (hy : y ≠ 0) (hu : u ≠ 0)
    (hv : v ≠ 0) (h : v = -(y + u)) :
    (c * y⁻¹ ^ m + d * u⁻¹ ^ m + e * v⁻¹ ^ m) * (y * u * v) ^ m
      = (-1) ^ m * c * (u * (y + u)) ^ m + (-1) ^ m * d * (y * (y + u)) ^ m + e * (u * y) ^ m := by
  have hyuv1 : y * u * v = y * (u * v) := by ring
  have hyuv2 : y * u * v = u * (y * v) := by ring
  have hyuv3 : y * u * v = v * (u * y) := by ring
  have hterm1 : c * y⁻¹ ^ m * (y * u * v) ^ m = c * (u * v) ^ m := by
    rw [hyuv1]
    have ha : c * y⁻¹ ^ m * (y * (u * v)) ^ m = c * (y⁻¹ ^ m * (y * (u * v)) ^ m) := by ring
    rw [ha]
    exact congr_arg (fun x => c * x) (cancel_pow y (u * v) m hy)
  have hterm2 : d * u⁻¹ ^ m * (y * u * v) ^ m = d * (y * v) ^ m := by
    rw [hyuv2]
    have ha : d * u⁻¹ ^ m * (u * (y * v)) ^ m = d * (u⁻¹ ^ m * (u * (y * v)) ^ m) := by ring
    rw [ha]
    exact congr_arg (fun x => d * x) (cancel_pow u (y * v) m hu)
  have hterm3 : e * v⁻¹ ^ m * (y * u * v) ^ m = e * (u * y) ^ m := by
    rw [hyuv3]
    have ha : e * v⁻¹ ^ m * (v * (u * y)) ^ m = e * (v⁻¹ ^ m * (v * (u * y)) ^ m) := by ring
    rw [ha]
    exact congr_arg (fun x => e * x) (cancel_pow v (u * y) m hv)
  have h1 : (c * y⁻¹ ^ m + d * u⁻¹ ^ m + e * v⁻¹ ^ m) * (y * u * v) ^ m
      = c * (u * v) ^ m + d * (y * v) ^ m + e * (u * y) ^ m := by
    rw [add_mul, add_mul, hterm1, hterm2, hterm3]
  have huv : u * v = -(u * (y + u)) := by rw [h]; ring
  have hyv : y * v = -(y * (y + u)) := by rw [h]; ring
  have h3 : (u * v) ^ m = (-1) ^ m * (u * (y + u)) ^ m := by rw [huv, neg_pow]
  have h4 : (y * v) ^ m = (-1) ^ m * (y * (y + u)) ^ m := by rw [hyv, neg_pow]
  rw [h1, h3, h4]
  ring

/-- For y with trace 0, not 0, the trace of c y^(-m), times a factor that is not 0, is a polynomial in y. -/
theorem trace_neg {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (c y : K) (m : ℕ) (hy0 : y ≠ 0)
    (hy : Algebra.trace F K y = 0) :
    algebraMap F K (Algebra.trace F K (c * y⁻¹ ^ m)) * (y * y ^ q * y ^ (q ^ 2)) ^ m
      = (C ((-1) ^ m * c) * (X ^ q * (X + X ^ q)) ^ m + C ((-1) ^ m * c ^ q) * (X * (X + X ^ q)) ^ m
          + C (c ^ (q ^ 2)) * (X ^ (q + 1)) ^ m : K[X]).eval y := by
  have hpow := pow_q_sq hq h3 y hy
  rw [trace_sum hq h3 (c * y⁻¹ ^ m)]
  have hL1 : (c * y⁻¹ ^ m : K) ^ q = c ^ q * (y ^ q)⁻¹ ^ m := by
    rw [mul_pow]
    have hL : (y⁻¹ ^ m) ^ q = (y ^ q)⁻¹ ^ m := by
      calc
        (y⁻¹ ^ m) ^ q = (y⁻¹) ^ (m * q) := by rw [← pow_mul]
        _ = (y ^ (m * q))⁻¹ := by rw [inv_pow]
        _ = (y ^ (q * m))⁻¹ := by rw [Nat.mul_comm]
        _ = (y ^ q)⁻¹ ^ m := by rw [inv_pow, pow_mul]
    rw [hL]
  have hL2 : (c * y⁻¹ ^ m : K) ^ (q ^ 2) = c ^ (q ^ 2) * (y ^ (q ^ 2))⁻¹ ^ m := by
    rw [mul_pow]
    have hL : (y⁻¹ ^ m) ^ (q ^ 2) = (y ^ (q ^ 2))⁻¹ ^ m := by
      calc
        (y⁻¹ ^ m) ^ (q ^ 2) = (y⁻¹) ^ (m * q ^ 2) := by rw [← pow_mul]
        _ = (y ^ (m * q ^ 2))⁻¹ := by rw [inv_pow]
        _ = (y ^ (q ^ 2 * m))⁻¹ := by rw [Nat.mul_comm]
        _ = (y ^ (q ^ 2))⁻¹ ^ m := by rw [inv_pow, pow_mul]
    rw [hL]
  rw [hL1, hL2]
  have hneg := neg_algebra c (c ^ q) (c ^ (q ^ 2)) y (y ^ q) (y ^ (q ^ 2)) m hy0
      (pow_ne_zero _ hy0) (pow_ne_zero _ hy0) hpow
  rw [hneg]
  have hlast : (y ^ q * y) ^ m = (y ^ (q + 1)) ^ m := by
    rw [← pow_succ]
  rw [hlast]
  have hR : eval y (C ((-1) ^ m * c) * (X ^ q * (X + X ^ q)) ^ m
      + C ((-1) ^ m * c ^ q) * (X * (X + X ^ q)) ^ m
      + C (c ^ (q ^ 2)) * (X ^ (q + 1)) ^ m)
      = (-1) ^ m * c * (y ^ q * (y + y ^ q)) ^ m
          + (-1) ^ m * c ^ q * (y * (y + y ^ q)) ^ m
          + c ^ (q ^ 2) * (y ^ (q + 1)) ^ m := by
    simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [hR]

open Classical in
/-- At most m groups of zeros for the power m. -/
theorem zeros_pos {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (c : K) (hc : c ≠ 0) (m N : ℕ)
    (hm : 2 ≤ m) (hmq : m + 1 < q) (hmK : (m : K) ≠ 0)
    (hN : (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)).card = N * (q - 1)) : N ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  let P : K[X] := C c * X ^ m + C (c ^ (k + 1)) * X ^ (m * (k + 1))
    + C ((-1) ^ m * c ^ ((k + 1) ^ 2)) * (X + X ^ (k + 1)) ^ m
  have hcoeff : P.coeff (m + k) = (m : K) * ((-1) ^ m * c ^ ((k + 1) ^ 2)) := by
    exact pos_coeff c (c ^ (k + 1)) ((-1) ^ m * c ^ ((k + 1) ^ 2)) m k hm hk
  have hP : P ≠ 0 := by
    intro h
    have h0 : P.coeff (m + k) = 0 := by simpa [h] using (Polynomial.coeff_zero (m + k))
    have hnz : (m : K) * ((-1) ^ m * c ^ ((k + 1) ^ 2)) ≠ 0 := by
      have hneg1 : (-1 : K) ≠ 0 := (neg_ne_zero (a := (1 : K))).mpr (one_ne_zero (α := K))
      exact mul_ne_zero hmK (mul_ne_zero (pow_ne_zero m hneg1) (pow_ne_zero ((k + 1) ^ 2) hc))
    rw [hcoeff] at h0
    exact hnz h0
  let Sset := Finset.image (fun x : Kˣ => (x : K))
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K) ^ m) = 0))
  have hScard : Sset.card = N * ((k + 1) - 1) := by
    have himg : Sset.card = (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)).card := by
      simpa [Sset] using Finset.card_image_of_injective
        (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
          ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)) (f := Units.val)
        Units.val_injective
    rw [himg]
    exact hN
  have hroots : ∀ y ∈ Sset, P.eval y = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hy0 : Algebra.trace F K (x : K) = 0 := (Finset.mem_filter.mp hx).right.1
    have h1 : Algebra.trace F K (c * (x : K) ^ m) = 0 := (Finset.mem_filter.mp hx).right.2
    have hLHS : algebraMap F K (Algebra.trace F K (c * (x : K) ^ m)) = 0 := by
      rw [h1]
      exact map_zero (f := (algebraMap F K))
    have htp := trace_pos hq h3 c (x : K) m hy0
    dsimp [P]
    simpa [hLHS] using htp.symm
  have hhd : P.natDegree ≤ m * (k + 1) := by
    exact pos_degree c (c ^ (k + 1)) ((-1) ^ m * c ^ ((k + 1) ^ 2)) m k hk
  exact zero_groups P hP m (k + 1) N hmq hhd Sset hroots hScard

open Classical in
/-- At most 2 m groups of zeros for the power -m. -/
theorem zeros_neg {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {q : ℕ}
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) (c : K) (hc : c ≠ 0) (m N : ℕ)
    (hm : 1 ≤ m) (hmq : 2 * m + 1 < q)
    (hN : (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)).card = N * (q - 1)) : N ≤ 2 * m := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  let P : K[X] := C ((-1) ^ m * c) * (X ^ (k + 1) * (X + X ^ (k + 1))) ^ m
    + C ((-1) ^ m * c ^ (k + 1)) * (X * (X + X ^ (k + 1))) ^ m
    + C (c ^ ((k + 1) ^ 2)) * (X ^ (k + 2)) ^ m
  have hcoeff : P.coeff (2 * m) = (-1) ^ m * c ^ (k + 1) := by
    exact neg_coeff ((-1) ^ m * c) ((-1) ^ m * c ^ (k + 1)) (c ^ ((k + 1) ^ 2)) m k hm hk
  have hP : P ≠ 0 := by
    intro h
    have h0 : P.coeff (2 * m) = 0 := by simpa [h] using (Polynomial.coeff_zero (2 * m))
    have hnz : (-1) ^ m * c ^ (k + 1) ≠ 0 := by
      have hneg1 : (-1 : K) ≠ 0 := (neg_ne_zero (a := (1 : K))).mpr (one_ne_zero (α := K))
      exact mul_ne_zero (pow_ne_zero m hneg1) (pow_ne_zero (k + 1) hc)
    rw [hcoeff] at h0
    exact hnz h0
  let Sset := Finset.image (fun x : Kˣ => (x : K))
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0))
  have hScard : Sset.card = N * ((k + 1) - 1) := by
    have himg : Sset.card = (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)).card := by
      simpa [Sset] using Finset.card_image_of_injective
        (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
          ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)) (f := Units.val)
        Units.val_injective
    rw [himg]
    exact hN
  have hroots : ∀ y ∈ Sset, P.eval y = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hy0 : Algebra.trace F K (x : K) = 0 := (Finset.mem_filter.mp hx).right.1
    have h1 : Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0 := (Finset.mem_filter.mp hx).right.2
    have hyx : (x : K) ≠ 0 := by
      intro h
      have h1u : (x : K) * x.inv = 1 := Units.val_inv x
      rw [h, zero_mul] at h1u
      exact one_ne_zero h1u.symm
    have hLHS0 : algebraMap F K (Algebra.trace F K (c * (x : K)⁻¹ ^ m)) = 0 := by
      rw [h1]
      exact map_zero (f := (algebraMap F K))
    have htp := trace_neg hq h3 c (x : K) m hyx hy0
    rw [hLHS0, zero_mul] at htp
    exact htp.symm
  have hhd : P.natDegree ≤ 2 * m * (k + 1) := by
    exact neg_degree ((-1) ^ m * c) ((-1) ^ m * c ^ (k + 1)) (c ^ ((k + 1) ^ 2)) m k hk
  exact zero_groups P hP (2 * m) (k + 1) N hmq hhd Sset hroots hScard

end

section

open Classical in
/-- If f is a bijection and the property p of f (k, a) depends only on k, then the elements
with p come in groups of q - 1. -/
theorem card_groups {A F K : Type*} [Fintype A] [Field F] [Fintype F] [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card F = q) (f : A × Fˣ → Kˣ) (hf : Function.Bijective f)
    (p : Kˣ → Prop) (r : A → Prop) (h : ∀ k a, p (f (k, a)) ↔ r k) :
    (Finset.univ.filter p).card = (Finset.univ.filter r).card * (q - 1) := by
  have h1 : ((Finset.univ.filter r) ×ˢ (Finset.univ : Finset Fˣ)).card = (Finset.univ.filter p).card := by
    apply Finset.card_bijective f hf
    intro z
    simp [Finset.mem_product, Finset.mem_filter]
    exact (h z.1 z.2).symm
  have hU : (Finset.univ : Finset Fˣ).card = q - 1 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hq]
  rw [← h1, Finset.card_product, hU]

end

section

/-- A factor a from F does not change whether the trace of c x^m is 0. -/
theorem trace_scale {F K : Type*} [Field F] [Field K] [Algebra F K] (c x : K) (a : Fˣ) (m : ℕ) :
    Algebra.trace F K (c * (x * algebraMap F K a) ^ m) = 0 ↔ Algebra.trace F K (c * x ^ m) = 0 := by
  have h1 : c * (x * algebraMap F K a : K) ^ m = algebraMap F K ((a : F) ^ m) * (c * x ^ m) := by
    calc
      c * (x * algebraMap F K a : K) ^ m = c * (x ^ m * (algebraMap F K a : K) ^ m) := by rw [mul_pow]
      _ = c * (x ^ m * algebraMap F K ((a : F) ^ m)) := by rw [map_pow]
      _ = algebraMap F K ((a : F) ^ m) * (c * x ^ m) := by ring
  rw [h1]
  have htr : Algebra.trace F K (algebraMap F K ((a : F) ^ m) * (c * x ^ m))
      = (a : F) ^ m * Algebra.trace F K (c * x ^ m) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [htr]
  have hne : (a : F) ^ m ≠ 0 := by
    exact pow_ne_zero _ (Units.ne_zero a)
  constructor <;> intro H <;> simp_all [mul_eq_zero]

/-- The same for negative powers. -/
theorem trace_scale_inv {F K : Type*} [Field F] [Field K] [Algebra F K] (c x : K) (a : Fˣ) (m : ℕ) :
    Algebra.trace F K (c * (x * algebraMap F K a)⁻¹ ^ m) = 0
      ↔ Algebra.trace F K (c * x⁻¹ ^ m) = 0 := by
  have h_inv : (x * algebraMap F K a : K)⁻¹ = algebraMap F K ((a : F)⁻¹) * x⁻¹ := by
    calc
      (x * algebraMap F K a : K)⁻¹ = (algebraMap F K a : K)⁻¹ * x⁻¹ := by rw [mul_inv_rev]
      _ = algebraMap F K ((a : F)⁻¹) * x⁻¹ := by
        rw [map_inv₀]
  have h1 : (x * algebraMap F K a : K)⁻¹ ^ m = algebraMap F K ((a : F)⁻¹ ^ m) * x⁻¹ ^ m := by
    rw [h_inv, mul_pow, map_pow]
  have hmain : c * (x * algebraMap F K a : K)⁻¹ ^ m = algebraMap F K ((a : F)⁻¹ ^ m) * (c * x⁻¹ ^ m) := by
    rw [h1]
    ring
  rw [hmain]
  have htr : Algebra.trace F K (algebraMap F K ((a : F)⁻¹ ^ m) * (c * x⁻¹ ^ m))
      = (a : F)⁻¹ ^ m * Algebra.trace F K (c * x⁻¹ ^ m) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [htr]
  have hne : (a : F)⁻¹ ^ m ≠ 0 := by
    apply pow_ne_zero _
    exact inv_ne_zero (Units.ne_zero a)
  constructor <;> intro H <;> simp_all [mul_eq_zero]

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- Whether the trace of g^e is 0 depends only on e modulo n. -/
theorem trace_pow_mod
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (e : ℕ) (k : ZMod n) (he : (e : ZMod n) = k) :
    Algebra.trace F K ((g ^ e : Kˣ) : K) = 0 ↔ k ∈ singerSet F g n := by
  have hval : (e : ZMod n).val = k.val := congr_arg (fun z : ZMod n => z.val) he
  have hmod : e % n = k.val := by simpa [ZMod.val_natCast] using hval
  obtain ⟨c, hc0, hc⟩ := gn_is_scalar hn hq h3 g hg
  have hsc0 : c ^ (e / n) ≠ 0 := pow_ne_zero (e / n) hc0
  let x : K := ((g ^ k.val : Kˣ) : K)
  let s : K := algebraMap F K (c ^ (e / n))
  have hco : ((g ^ e : Kˣ) : K) = (g : K) ^ e := rfl
  have hco_n : (g ^ n : K) = (g : K) ^ n := rfl
  have hgn : (g : K) ^ n = algebraMap F K c := hco_n.symm.trans hc.symm
  have hprod : ((g ^ e : Kˣ) : K) = x * s := by
    calc ((g ^ e : Kˣ) : K)
        = (g : K) ^ e := hco
      _ = (g : K) ^ (e % n + n * (e / n)) := by
        exact congr_arg (fun i : ℕ => (g : K) ^ i) (Nat.mod_add_div e n).symm
      _ = (g : K) ^ (e % n) * (g : K) ^ (n * (e / n)) := by rw [pow_add]
      _ = (g : K) ^ (e % n) * ((g : K) ^ n) ^ (e / n) := by rw [pow_mul]
      _ = (g : K) ^ (k.val) * ((g : K) ^ n) ^ (e / n) := by rw [hmod]
      _ = (g : K) ^ (k.val) * (algebraMap F K c) ^ (e / n) := by rw [hgn]
      _ = (g : K) ^ (k.val) * algebraMap F K (c ^ (e / n)) := by rw [← map_pow]
      _ = x * s := by
        have hx : x = (g : K) ^ (k.val) := rfl
        have hs : s = algebraMap F K (c ^ (e / n)) := rfl
        rw [hx, hs]
  have hred : Algebra.trace F K (x * s) = 0
      ↔ Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 := by
    have htm := trace_mul_algebraMap_eq_zero hsc0 x
    have hcomm : x * s = s * x := mul_comm x s
    have hs : s = algebraMap F K (c ^ (e / n)) := rfl
    have hx : x = ((g ^ k.val : Kˣ) : K) := rfl
    rw [hcomm, hs, hx]
    exact htm
  have hL : Algebra.trace F K ((g ^ e : Kˣ) : K) = 0
      ↔ Algebra.trace F K (x * s) = 0 := by rw [hprod]
  have hss : k ∈ singerSet F g n ↔ Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 := by
    simp [singerSet, Finset.mem_univ]
  exact Iff.trans (Iff.trans hL hred) hss.symm

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- Only powers. -/
theorem unit_powers {G : Type*} [CommGroup G] (g : G) (a b m : ℕ) :
    g ^ a * (g ^ b) ^ m = g ^ (a + m * b) := by
  rw [← pow_mul, ← pow_add, mul_comm b m]

/-- The second condition, in the words of the Singer set. -/
theorem shifted_mem
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (m : ℕ) (t k : ZMod n) :
    Algebra.trace F K (((g ^ t.val : Kˣ) : K) * ((g ^ k.val : Kˣ) : K) ^ m) = 0
      ↔ t + m * k ∈ singerSet F g n := by
  rw [← Units.coeHom_apply (g ^ k.val),
      ← map_pow (Units.coeHom K) (g ^ k.val) m,
      ← Units.coeHom_apply (g ^ t.val),
      ← map_mul (Units.coeHom K) (g ^ t.val) ((g ^ k.val) ^ m),
      unit_powers g t.val k.val m,
      Units.coeHom_apply (g ^ (t.val + m * k.val))]
  exact trace_pow_mod hn hq h3 g hg (t.val + m * k.val) (t + m * k)
    (by push_cast; simp [ZMod.natCast_zmod_val])

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- The two conditions do not notice the factor from F. -/
theorem group_equiv (g : Kˣ) (c : K) (m : ℕ) (k : ZMod n) (a : Fˣ) :
    (Algebra.trace F K ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) ^ m) = 0)
    ↔ (Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0) := by
  let x := ((g ^ k.val : Kˣ) : K)
  have hx : ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) = x * algebraMap F K a := by
    dsimp [x]
  rw [hx]
  refine and_congr ?_ ?_
  · rw [mul_comm x (algebraMap F K a)]
    exact trace_mul_algebraMap_eq_zero a.ne_zero x
  · exact trace_scale c x a m

open Classical in
/-- The zeros come in groups of q - 1, one group for each exponent k. -/
theorem zeros_grouped
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (c : K) (m : ℕ) :
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)).card
    = (Finset.univ.filter (fun k : ZMod n => Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0)).card * (q - 1) := by
  classical
  convert card_groups hq (fun p : ZMod n × Fˣ => g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2)
    (rep_bijective hn hq h3 g hg)
    (fun x : Kˣ => Algebra.trace F K (x : K) = 0 ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)
    (fun k : ZMod n => Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0)
    (fun k a => group_equiv g c m k a)

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- At most m members k of the Singer set have t + m k in the Singer set. -/
theorem singer_count_pos
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (m : ℕ) (hm : 2 ≤ m) (hmq : m + 1 < q) (hmK : (m : K) ≠ 0) (t : ZMod n) :
    ((singerSet F g n).filter (fun k => t + m * k ∈ singerSet F g n)).card ≤ m := by
  classical
  let c := ((g ^ t.val : Kˣ) : K)
  have hc : c ≠ 0 := Units.ne_zero (g ^ t.val)
  let S := (Finset.univ.filter (fun k : ZMod n =>
        Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
          ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0))
  have hgrp : (Finset.univ.filter (fun x : Kˣ =>
        Algebra.trace F K (x : K) = 0
          ∧ Algebra.trace F K (c * (x : K) ^ m) = 0)).card = S.card * (q - 1) :=
    zeros_grouped hn hq h3 g hg c m
  have hle : S.card ≤ m := zeros_pos hq h3 c hc m S.card hm hmq hmK hgrp
  have heq : (singerSet F g n).filter (fun k => t + m * k ∈ singerSet F g n) = S := by
    ext k
    rw [Finset.mem_filter]
    have h1 : k ∈ singerSet F g n ↔ Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 := by
      simp [singerSet]
    have h2 : t + m * k ∈ singerSet F g n
        ↔ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0 := by
      simpa [c] using (shifted_mem hn hq h3 g hg m t k).symm
    have hS : k ∈ S ↔
        Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
          ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K) ^ m) = 0 := by
      simp [S]
    rw [h1, h2, hS]
  rw [heq]
  exact hle

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- The inverse of a power of g is again a power of g with a natural exponent. -/
theorem inv_power {G : Type*} [Group G] [Finite G] (g : G) (k : ℕ) (hk : k ≤ Nat.card G) :
    (g ^ k)⁻¹ = g ^ (Nat.card G - k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_cancel' hk]
  exact pow_card_eq_one'

/-- The number of units of K is a multiple of n. -/
theorem card_units_eq
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) :
    Nat.card Kˣ = n * (q - 1) := by
  have hcard : Nat.card Kˣ = Nat.card K - 1 := Nat.card_units K
  have hNatK : Nat.card K = q ^ 3 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := K), hq, h3]
  have hLHS : Nat.card Kˣ = q ^ 3 - 1 := by
    rw [hcard, hNatK]
  have hq1 : 1 ≤ q := by
    have h := Fintype.card_pos (α := F)
    rw [hq] at h
    omega
  obtain ⟨r, hqr⟩ : ∃ r, q = r + 1 := Nat.exists_eq_add_of_le' hq1
  have hnum : q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
    subst hqr
    simp only [Nat.add_sub_cancel_right]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [hLHS, hnum]
  rw [← hn]

/-- The second condition for a negative multiplier, in the words of the Singer set. -/
theorem shifted_mem_neg
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (m : ℕ) (t k : ZMod n) :
    Algebra.trace F K (((g ^ t.val : Kˣ) : K) * (((g ^ k.val : Kˣ) : K))⁻¹ ^ m) = 0
      ↔ t - m * k ∈ singerSet F g n := by
  set N := Nat.card (Kˣ)
  have hN : N = n * (q - 1) := card_units_eq hn hq h3
  have hq2 : 1 < q := by
    have h := Fintype.one_lt_card (α := F)
    rw [hq] at h
    exact h
  have hq4 : 1 ≤ q - 1 := by
    omega
  have hnle : n ≤ N := by
    rw [hN]
    calc
      n = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * (q - 1) := Nat.mul_le_mul_left n hq4
  have hklt : k.val ≤ N := by
    have hkn : k.val < n := ZMod.val_lt k
    omega
  have hUnit : (g ^ t.val) * ((g ^ k.val)⁻¹) ^ m = g ^ (t.val + (N - k.val) * m) := by
    rw [inv_power g (k.val) hklt, ← pow_mul, ← pow_add]
  have hE : ((g ^ t.val : Kˣ) : K) * (((g ^ k.val : Kˣ) : K))⁻¹ ^ m = ((g ^ (t.val + (N - k.val) * m) : Kˣ) : K) := by
    rw [← hUnit, ← Units.val_inv_eq_inv_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  have he : ((t.val + (N - k.val) * m : ℕ) : ZMod n) = t - m * k := by
    have hNcast : (N : ZMod n) = 0 := by
      rw [hN]
      simp [ZMod.natCast_self]
    have ht : (t.val : ZMod n) = t := ZMod.natCast_zmod_val t
    have hk : (k.val : ZMod n) = k := ZMod.natCast_zmod_val k
    have hNsub : ((N - k.val : ℕ) : ZMod n) = 0 - k := by
      rw [Nat.cast_sub hklt, hNcast, hk]
    rw [Nat.cast_add, Nat.cast_mul, ht, hNsub]
    ring
  rw [hE]
  exact trace_pow_mod hn hq h3 g hg (t.val + (N - k.val) * m) (t - m * k) he

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- The two conditions do not notice the factor from F. -/
theorem group_equiv_inv (g : Kˣ) (c : K) (m : ℕ) (k : ZMod n) (a : Fˣ) :
    (Algebra.trace F K ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K)⁻¹ ^ m) = 0)
    ↔ (Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0) := by
  let x := ((g ^ k.val : Kˣ) : K)
  have hx : ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom a : Kˣ) : K) = x * algebraMap F K a := by
    dsimp [x]
  rw [hx]
  refine and_congr ?_ ?_
  · rw [mul_comm x (algebraMap F K a)]
    exact trace_mul_algebraMap_eq_zero a.ne_zero x
  · exact trace_scale_inv c x a m

open Classical in
/-- The zeros come in groups of q - 1, one group for each exponent k. -/
theorem zeros_grouped_inv
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (c : K) (m : ℕ) :
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0
      ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)).card
    = (Finset.univ.filter (fun k : ZMod n => Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
      ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0)).card * (q - 1) := by
  classical
  convert card_groups hq (fun p : ZMod n × Fˣ => g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2)
    (rep_bijective hn hq h3 g hg)
    (fun x : Kˣ => Algebra.trace F K (x : K) = 0 ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)
    (fun k : ZMod n => Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0)
    (fun k a => group_equiv_inv g c m k a)

end

section
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]

/-- At most 2 m members k of the Singer set have t - m k in the Singer set. -/
theorem singer_count_neg
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (m : ℕ) (hm : 1 ≤ m) (hmq : 2 * m + 1 < q) (t : ZMod n) :
    ((singerSet F g n).filter (fun k => t - m * k ∈ singerSet F g n)).card ≤ 2 * m := by
  classical
  let c := ((g ^ t.val : Kˣ) : K)
  have hc : c ≠ 0 := Units.ne_zero (g ^ t.val)
  let S := (Finset.univ.filter (fun k : ZMod n =>
        Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
          ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0))
  have hgrp : (Finset.univ.filter (fun x : Kˣ =>
        Algebra.trace F K (x : K) = 0
          ∧ Algebra.trace F K (c * (x : K)⁻¹ ^ m) = 0)).card = S.card * (q - 1) :=
    zeros_grouped_inv hn hq h3 g hg c m
  have hle : S.card ≤ 2 * m := zeros_neg hq h3 c hc m S.card hm hmq hgrp
  have heq : (singerSet F g n).filter (fun k => t - m * k ∈ singerSet F g n) = S := by
    ext k
    rw [Finset.mem_filter]
    have h1 : k ∈ singerSet F g n ↔ Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0 := by
      simp [singerSet]
    have h2 : t - m * k ∈ singerSet F g n
        ↔ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0 := by
      simpa [c] using (shifted_mem_neg hn hq h3 g hg m t k).symm
    have hS : k ∈ S ↔
        Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0
          ∧ Algebra.trace F K (c * ((g ^ k.val : Kˣ) : K)⁻¹ ^ m) = 0 := by
      simp [S]
    rw [h1, h2, hS]
  rw [heq]
  exact hle

end

end PlaneBox.Counts
