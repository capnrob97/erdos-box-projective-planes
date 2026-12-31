import PlaneBox.Facts

/-!
# Sums of two sets stay close to their average

Proved by Floyd and Bonnie, checked by Claude.
-/

namespace PlaneBox.Facts

/-- Only sums of real numbers: the product of the deviations, written out. -/
theorem prod_expand {ι : Type*} [Fintype ι] (g h : ι → ℝ) (a b : ℝ)
    (hg : ∑ i, g i = Fintype.card ι * a) (hh : ∑ i, h i = Fintype.card ι * b) :
    ∑ i, (g i - a) * (h i - b) = ∑ i, g i * h i - Fintype.card ι * a * b := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hg, hh]
  ring

/-- Part of a sum of squares, with minus signs in the index. Here g is any function. -/
theorem part_sq {n : ℕ} [NeZero n] (g : ZMod n → ℝ) (a : ℝ) (T : Finset (ZMod n)) :
    (∑ t ∈ T, (g (-t) - a)) ^ 2 ≤ T.card * ∑ r : ZMod n, (g r - a) ^ 2 := by
  -- Step 1: Cauchy-Schwarz: (∑ f)^2 ≤ T.card * ∑ f^2
  have h_cs : (∑ t ∈ T, (g (-t) - a)) ^ 2 ≤ (T.card : ℝ) * ∑ t ∈ T, (g (-t) - a) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  -- Step 2: sum over T ≤ sum over all r, with -r on both sides
  have h_le_univ : (∑ t ∈ T, (g (-t) - a) ^ 2 : ℝ) ≤ ∑ r : ZMod n, (g (-r) - a) ^ 2 := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro r
    exact pow_two_nonneg _
  -- Step 3: reindex -r → r by negation equivalence
  have h_neg_eq : (∑ r : ZMod n, (g (-r) - a) ^ 2 : ℝ) = ∑ r : ZMod n, (g r - a) ^ 2 := by
    rw [Finset.sum_equiv (Equiv.neg (ZMod n))]
    <;> simp [Equiv.neg]
    <;> ring_nf
  calc
    _ ≤ (T.card : ℝ) * ∑ t ∈ T, (g (-t) - a) ^ 2 := h_cs
    _ ≤ (T.card : ℝ) * (∑ r : ZMod n, (g (-r) - a) ^ 2 : ℝ) := by gcongr
    _ = (T.card : ℝ) * ∑ r : ZMod n, (g r - a) ^ 2 := by rw [h_neg_eq]

/-- The number of pairs with s + t in E. -/
theorem member_dev {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (S T E : Finset (ZMod n))
    (hE : UniqueDiff E) (hc : E.card = q + 1) :
    ((∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
      - (q + 1) * S.card * T.card / n) ^ 2 ≤ q * S.card * T.card := by
  let g : ZMod n → ℝ := fun r => ((S.filter (fun s => s - r ∈ E)).card : ℝ)
  let a : ℝ := (q + 1) * S.card / n

  -- Termwise: ((S.filter s+t∈E).card : ℝ) = g(-t)
  have h_tw : ∀ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ) = g (-t) := by
    intro t ht
    dsimp only [g]
    congr
    ext s
    rw [sub_neg_eq_add]

  -- Sum: ∑ ((S filter s+t∈E).card : ℝ) = ∑ g(-t)
  have h_sum_eq : (∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
          = ∑ t ∈ T, g (-t) := by
    rw [Finset.sum_congr rfl h_tw]

  -- Constant: (q+1)*S.card*T.card/n = T.card * a
  have h_const : (q + 1) * S.card * T.card / (n : ℝ) = (T.card : ℝ) * a := by
    dsimp only [a]
    ring_nf

  -- Sum of constant equals T.card * a
  have h_sum_const : (∑ t ∈ T, a) = (T.card : ℝ) * a := by
    rw [Finset.sum_const]
    simp [nsmul_eq_mul]

  -- LHS = ∑ (g(-t) - a)
  have h_lhs :
    (∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
      - (q + 1) * S.card * T.card / (n : ℝ)
    = ∑ t ∈ T, (g (-t) - a) := by
    rw [h_sum_eq]
    rw [h_const]
    rw [← h_sum_const]
    rw [Finset.sum_sub_distrib]

  -- part_sq gives the key inequality
  have h_part : (∑ t ∈ T, (g (-t) - a)) ^ 2 ≤ (T.card : ℝ) * ∑ r : ZMod n, (g r - a) ^ 2 :=
    part_sq g a T

  -- shift_dev bounds the RHS sum
  have h_shift : ∑ r : ZMod n, (g r - a) ^ 2 ≤ (q : ℝ) * S.card := by
    dsimp only [g, a]
    exact shift_dev hn S E hE hc

  -- Chain
  calc
    _ = (∑ t ∈ T, (g (-t) - a)) ^ 2 := by rw [h_lhs]
    _ ≤ (T.card : ℝ) * ∑ r : ZMod n, (g r - a) ^ 2 := h_part
    _ ≤ (T.card : ℝ) * ((q : ℝ) * S.card) := by gcongr
    _ = (q : ℝ) * S.card * (T.card : ℝ) := by ring

/-- The first counts, added up. -/
theorem sum_left {n q : ℕ} [NeZero n] (S D : Finset (ZMod n)) (hc : D.card = q + 1) :
    ∑ r : ZMod n, ((S.filter (fun s => s - r ∈ D)).card : ℝ) = (q + 1) * S.card := by
  norm_cast
  rw [sum_card_shift S D]
  rw [hc, mul_comm]

/-- The second counts, added up. -/
theorem sum_right {n q : ℕ} [NeZero n] (T D : Finset (ZMod n)) (hc : D.card = q + 1) :
    ∑ r : ZMod n, ((T.filter (fun t => t + r ∈ D)).card : ℝ) = (q + 1) * T.card := by
  calc
    (∑ r : ZMod n, (T.filter (fun t => t + r ∈ D)).card : ℝ)
    = (∑ r : ZMod n, (T.filter (fun t => t - r ∈ D)).card : ℝ) := by
        rw [← Equiv.sum_comp (Equiv.neg (ZMod n))]
        congr
        ext r
        congr
        ext t
        simp
        rw [sub_eq_add_neg]
      _ = (q + 1 : ℝ) * T.card := by
        norm_cast
        rw [sum_card_shift T D, hc] <;> ring

theorem avg_back (x n : ℝ) (hn : n ≠ 0) : x = n * (x / n) := by
  field_simp [hn]

theorem avg_prod (x y n : ℝ) (hn : n ≠ 0) : n * (x / n) * (y / n) = x * y / n := by
  field_simp [hn]

/-- The sums s + t: the number of ways to write them as x + y with x, y in D, added up. -/
theorem reflect_dev {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (S T D : Finset (ZMod n))
    (hD : UniqueDiff D) (hc : D.card = q + 1) :
    ((∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
      - (q + 1) ^ 2 * S.card * T.card / n) ^ 2 ≤ q ^ 2 * S.card * T.card := by
  let g : ZMod n → ℝ := fun r => ((S.filter (fun s => s - r ∈ D)).card : ℝ)
  let h : ZMod n → ℝ := fun r => ((T.filter (fun t => t + r ∈ D)).card : ℝ)
  let a : ℝ := (q + 1 : ℝ) * S.card / n
  let b : ℝ := (q + 1 : ℝ) * T.card / n
  -- conv_sum in ℕ, cast to ℝ: the double sum equals ∑ r, g r * h r
  have h_conv : (∑ s ∈ S, ∑ t ∈ T, (D.filter (fun x => s + t - x ∈ D)).card : ℝ)
      = ∑ r, g r * h r := by
    dsimp only [g, h]
    exact_mod_cast conv_sum D S T
  -- sum of g over all r
  have h_sum_g : ∑ r, g r = (q + 1 : ℝ) * S.card := by
    dsimp only [g]
    have h1 : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card : ℕ) = (q + 1) * S.card := by
      have : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card : ℕ) = S.card * D.card := by
        simpa using sum_card_shift S D
      rw [this, hc] <;> ring
    exact_mod_cast h1
  -- sum of h over all r
  have h_sum_h : ∑ r, h r = (q + 1 : ℝ) * T.card := by
    dsimp only [h]
    have h_nat : ∑ r : ZMod n, (T.filter (fun t => t - r ∈ D)).card
        = T.card * D.card := by
      simpa using sum_card_shift T D
    calc
      (∑ r : ZMod n, (T.filter (fun t => t + r ∈ D)).card : ℝ)
      = (∑ r : ZMod n, (T.filter (fun t => t + -r ∈ D)).card : ℝ) := by
          rw [← Equiv.sum_comp (Equiv.neg (ZMod n))]
          simp
      _ = (∑ r : ZMod n, (T.filter (fun t => t - r ∈ D)).card : ℝ) := by
          congr
          ext r
          congr
          ext t
          rw [← sub_eq_add_neg]
      _ = ((q + 1 : ℝ) * T.card) := by
          norm_cast
          rw [h_nat, hc] <;> ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : ∑ i, g i = Fintype.card (ZMod n) * a := by
    rw [h_sum_g]
    dsimp [a]
    rw [ZMod.card]
    exact avg_back _ _ hn0
  have h2 : ∑ i, h i = Fintype.card (ZMod n) * b := by
    rw [h_sum_h]
    dsimp [b]
    rw [ZMod.card]
    exact avg_back _ _ hn0
  have h_diff_eq := prod_expand g h a b h1 h2
  have h_diff_eq_symm : ∑ r, (g r - a) * (h r - b) = (∑ r, g r * h r) - (n : ℝ) * a * b := by
    rw [h_diff_eq, ZMod.card]
  have h_nab : (n : ℝ) * a * b = (q + 1 : ℝ) ^ 2 * S.card * T.card / (n : ℝ) := by
    have ha : (a : ℝ) = (↑q + 1) * ↑S.card / ↑n := rfl
    have hb : (b : ℝ) = (↑q + 1) * ↑T.card / ↑n := rfl
    rw [ha, hb]
    rw [avg_prod ((↑q + 1) * ↑S.card) ((↑q + 1) * ↑T.card) (↑n) hn0]
    ring
  -- connect target to ∑(g-a)(h-b)
  have h_main : ((∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
      - (q + 1) ^ 2 * S.card * T.card / (n : ℝ)) ^ 2
      = (∑ r, (g r - a) * (h r - b)) ^ 2 := by
    rw [h_conv, ← h_nab, ← h_diff_eq_symm]
  -- Apply dev_mul
  have h_shift_s : ∑ r, (g r - a) ^ 2 ≤ (q : ℝ) * (S.card : ℝ) := shift_dev hn S D hD hc
  have h_shift_t : ∑ r, (h r - b) ^ 2 ≤ (q : ℝ) * (T.card : ℝ) := shift_dev_add hn T D hD hc
  have h_dev_mul_bound : (∑ r, (g r - a) * (h r - b)) ^ 2 ≤ (q : ℝ) * (S.card : ℝ) * (q : ℝ) * (T.card : ℝ) := by
    have temp := dev_mul g h a b ((q : ℝ) * (S.card : ℝ)) ((q : ℝ) * (T.card : ℝ)) h_shift_s h_shift_t
    convert temp using 1
    <;> ring
  -- Final bound
  calc
    _ ≤ (q : ℝ) * (S.card : ℝ) * (q : ℝ) * (T.card : ℝ) := by
        rw [h_main]
        exact h_dev_mul_bound
    _ = q ^ 2 * (S.card : ℝ) * (T.card : ℝ) := by ring

/-- Two deviations together. -/
theorem two_devs (q w x y : ℝ) (hx : x ^ 2 ≤ q ^ 2 * w) (hy : y ^ 2 ≤ q * w) :
    (x + y) ^ 2 ≤ 4 * q * (q + 3) * w / 3 := by
  calc
    (x + y) ^ 2 ≤ (4 : ℝ) / 3 * x ^ 2 + 4 * y ^ 2 := by nlinarith [sq_nonneg (x - 3 * y)]
    _ ≤ (4 : ℝ) / 3 * q ^ 2 * w + 4 * q * w := by nlinarith [hx, hy]
    _ = 4 * q * (q + 3) * w / 3 := by ring

/-- The room between the averages and 2 w is larger than that. -/
theorem room (q w n : ℝ) (hq : 9 ≤ q) (hw0 : 0 < w) (hn : 0 < n)
    (hw : 4 * n ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * w) :
    4 * q * (q + 3) * w / 3 < (q * (q - 1) * w / n) ^ 2 := by
  have h_rhs : (q * (q - 1) * w / n) ^ 2 = q ^ 2 * (q - 1) ^ 2 * w ^ 2 / n ^ 2 := by
    simp only [pow_two]
    ring
  rw [h_rhs]
  have hn2 : 0 < n ^ 2 := by positivity
  rw [lt_div_iff₀ hn2]
  have hpos : 0 < q * w / 3 := by
    have : 0 < q := by linarith
    positivity
  calc
    4 * q * (q + 3) * w / 3 * n ^ 2 = q * w / 3 * (4 * n ^ 2 * (q + 3)) := by ring
    _ < q * w / 3 * (3 * q * (q - 1) ^ 2 * w) := by
      exact mul_lt_mul_of_pos_left hw hpos
    _ = q ^ 2 * (q - 1) ^ 2 * w ^ 2 := by ring

/-- The averages and the room add up to 2 w. -/
theorem averages (q w n : ℝ) (hn0 : n ≠ 0) (hn : n = q ^ 2 + q + 1) :
    2 * w = (q + 1) ^ 2 * w / n + (q + 1) * w / n + q * (q - 1) * w / n := by
  field_simp [hn0]
  subst hn
  ring

/-- If (x+y)^2 < z^2 and z >= 0, then x+y < z. -/
lemma sum_lt_z {x y z : ℝ} (h_sq : (x + y) ^ 2 < z ^ 2) (hz : 0 ≤ z) : x + y < z := by
  have hfact : (x + y - z) * (x + y + z) < 0 := by
    have : (x + y - z) * (x + y + z) = (x + y) ^ 2 - z ^ 2 := by ring
    rw [this]; linarith
  by_contra h
  have : z ≤ x + y := by linarith
  have : 0 ≤ x + y + z := by linarith
  have : x + y - z ≥ 0 := by linarith
  have : (x + y - z) * (x + y + z) ≥ 0 := by
    nlinarith
  linarith [hfact]

/-- Only numbers: w pairs in all, u and p close to their averages, and w large. Then 2 w > u + p. -/
theorem final_numbers (q w u p : ℝ) (hq : 9 ≤ q) (hw0 : 0 < w)
    (hu : (u - (q + 1) ^ 2 * w / (q ^ 2 + q + 1)) ^ 2 ≤ q ^ 2 * w)
    (hp : (p - (q + 1) * w / (q ^ 2 + q + 1)) ^ 2 ≤ q * w)
    (hw : 4 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * w) : u + p < 2 * w := by
  let n : ℝ := q ^ 2 + q + 1
  have hn_pos : 0 < n := by
    have : n = q ^ 2 + q + 1 := rfl
    have : 0 < q ^ 2 + q + 1 := by nlinarith [sq_nonneg (q + 1/2)]
    linarith
  have hn0 : n ≠ 0 := by intro h; linarith
  let x : ℝ := u - (q + 1) ^ 2 * w / n
  let y : ℝ := p - (q + 1) * w / n
  let z : ℝ := q * (q - 1) * w / n
  have hx : x ^ 2 ≤ q ^ 2 * w := hu
  have hy : y ^ 2 ≤ q * w := hp
  have h_devs : (x + y) ^ 2 ≤ 4 * q * (q + 3) * w / 3 := two_devs q w x y hx hy
  have h_room : 4 * q * (q + 3) * w / 3 < z ^ 2 := room q w n hq hw0 hn_pos hw
  have h_sq : (x + y) ^ 2 < z ^ 2 := by linarith
  have hz : 0 ≤ z := by
    have : 0 < q := by linarith
    have : 0 < q - 1 := by linarith
    positivity
  have h_xy : x + y < z := sum_lt_z h_sq hz
  have h_avg : 2 * w = (q + 1) ^ 2 * w / n + (q + 1) * w / n + q * (q - 1) * w / n :=
    averages q w n hn0 (by rfl)
  calc
    u + p = (x + (q + 1) ^ 2 * w / n) + (y + (q + 1) * w / n) := by
      dsimp [x, y]; ring
    _ = x + y + (q + 1) ^ 2 * w / n + (q + 1) * w / n := by ring
    _ < z + (q + 1) ^ 2 * w / n + (q + 1) * w / n := by linarith
    _ = q * (q - 1) * w / n + (q + 1) ^ 2 * w / n + (q + 1) * w / n := by ring
    _ = 2 * w := by linarith [h_avg]

/-- Odd q, only the polynomials. -/
theorem poly_odd (q : ℝ) (hq : 9 ≤ q) :
    32 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * ((q ^ 2 - q) * (q ^ 2 - 3 * q)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ q = x + 9 := ⟨q - 9, by linarith, by ring⟩
  have h : 0 < (3 * (x + 9) * (x + 9 - 1) ^ 2 * ((x + 9) ^ 2 - (x + 9)) * ((x + 9) ^ 2 - 3 * (x + 9)) -
              32 * ((x + 9) ^ 2 + (x + 9) + 1) ^ 2 * (x + 9 + 3)) := by
    ring_nf
    positivity
  linarith [h]

/-- Even q, only the polynomials. -/
theorem poly_even (q : ℝ) (hq : 32 ≤ q) :
    200 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * ((q ^ 2 - 4 * q) * (q ^ 2 - 9 * q)) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ q = x + 32 := ⟨q - 32, by linarith, by ring⟩
  have h : 0 < (3 * (x + 32) * (x + 32 - 1) ^ 2 * ((x + 32) ^ 2 - 4 * (x + 32)) * ((x + 32) ^ 2 - 9 * (x + 32)) -
              200 * ((x + 32) ^ 2 + (x + 32) + 1) ^ 2 * (x + 32 + 3)) := by
    ring_nf
    positivity
  linarith [h]

/-- Odd q: the lower bounds for the zeros are large enough. -/
theorem numbers_odd (q a b : ℝ) (hq : 9 ≤ q) (ha : q ^ 2 - q ≤ 2 * a) (hb : q ^ 2 - 3 * q ≤ 4 * b) :
    4 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b) := by
  have hq₂₁ : 0 ≤ q ^ 2 - q := by nlinarith
  have hq₂₃ : 0 ≤ q ^ 2 - 3 * q := by nlinarith
  have hab : (q ^ 2 - q) * (q ^ 2 - 3 * q) ≤ 2 * a * 4 * b := by
    nlinarith [mul_le_mul ha hb (by nlinarith) (by nlinarith)]
  have hab₂ : (q ^ 2 - q) * (q ^ 2 - 3 * q) ≤ 8 * (a * b) := by
    ring_nf at hab ⊢
    nlinarith
  have hpos : 0 ≤ 3 * q * (q - 1) ^ 2 := by nlinarith
  have hmain : 32 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (8 * (a * b)) := by
    have hleft : 32 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * ((q ^ 2 - q) * (q ^ 2 - 3 * q)) := poly_odd q hq
    have hright : 3 * q * (q - 1) ^ 2 * ((q ^ 2 - q) * (q ^ 2 - 3 * q)) ≤ 3 * q * (q - 1) ^ 2 * (8 * (a * b)) := by
      exact mul_le_mul_of_nonneg_left hab₂ hpos
    nlinarith
  nlinarith

/-- Even q. -/
theorem numbers_even (q a b : ℝ) (hq : 32 ≤ q) (ha : q ^ 2 - 4 * q ≤ 5 * a) (hb : q ^ 2 - 9 * q ≤ 10 * b) :
    4 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b) := by
  have hq₂₄ : 0 ≤ q ^ 2 - 4 * q := by nlinarith
  have hq₂₉ : 0 ≤ q ^ 2 - 9 * q := by nlinarith
  have hab : (q ^ 2 - 4 * q) * (q ^ 2 - 9 * q) ≤ 5 * a * 10 * b := by
    nlinarith [mul_le_mul ha hb (by nlinarith) (by nlinarith)]
  have hab₂ : (q ^ 2 - 4 * q) * (q ^ 2 - 9 * q) ≤ 50 * (a * b) := by
    ring_nf at hab ⊢
    nlinarith
  have hpos : 0 ≤ 3 * q * (q - 1) ^ 2 := by nlinarith
  have hmain : 200 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (50 * (a * b)) := by
    have hleft : 200 * (q ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * ((q ^ 2 - 4 * q) * (q ^ 2 - 9 * q)) := poly_even q hq
    have hright : 3 * q * (q - 1) ^ 2 * ((q ^ 2 - 4 * q) * (q ^ 2 - 9 * q)) ≤ 3 * q * (q - 1) ^ 2 * (50 * (a * b)) := by
      exact mul_le_mul_of_nonneg_left hab₂ hpos
    nlinarith
  nlinarith

end PlaneBox.Facts
