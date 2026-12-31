import PlaneBox.Stage1
import PlaneBox.Stage3
import PlaneBox.Counts
import PlaneBox.Sets
import PlaneBox.Given2

/-!
# Stage 4: the exact numbers for all prime powers q ≥ 5
-/

namespace PlaneBox

/-- (a) The three small sizes with sets written out. -/
theorem exact_57 : IsGreatest (Sizes3 3 57 57) (57 ^ 2 + 3 * (57 * (7 + 1))) := by
  have hn : (57 : ℕ) = 7 ^ 2 + 7 + 1 := by decide
  obtain ⟨hA, hB, hC, hAB, hAC, hBC, cA, cB, cC⟩ := sets_57
  exact isGreatest_of_sets hn A57 B57 C57 hA hB hC hAB hAC hBC cA cB cC

theorem exact_73 : IsGreatest (Sizes3 3 73 73) (73 ^ 2 + 3 * (73 * (8 + 1))) := by
  have hn : (73 : ℕ) = 8 ^ 2 + 8 + 1 := by decide
  obtain ⟨hA, hB, hC, hAB, hAC, hBC, cA, cB, cC⟩ := sets_73
  exact isGreatest_of_sets hn A73 B73 C73 hA hB hC hAB hAC hBC cA cB cC

theorem exact_273 : IsGreatest (Sizes3 3 273 273) (273 ^ 2 + 3 * (273 * (16 + 1))) := by
  have hn : (273 : ℕ) = 16 ^ 2 + 16 + 1 := by decide
  obtain ⟨hA, hB, hC, hAB, hAC, hBC, cA, cB, cC⟩ := sets_273
  exact isGreatest_of_sets hn A273 B273 C273 hA hB hC hAB hAC hBC cA cB cC

/-- The shared core of (b) and (c): from the Singer set, a multiplier `t` that is
the characteristic cast into `ZMod n`, bounds M = m, N = 2 * m, we get three disjoint sets. -/
theorem exact_aux {n q m : ℕ} [NeZero n]
    {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (h9 : 9 ≤ q)
    (g : Kˣ) (hqF : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (ht : IsUnit ((m : ℕ) : ZMod n))
    (hmK : (m : K) ≠ 0) (hM2 : 2 ≤ m) (hmq : 2 * m + 1 < q)
    (hnum : ∀ a b : ℝ, (q : ℝ) ^ 2 + q ≤ (m : ℝ) * a + (m : ℝ) * q →
      (q : ℝ) ^ 2 + q ≤ ((2 : ℕ) : ℝ) * m * b + ((2 : ℕ) : ℝ) * m * q →
      4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b)) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  -- D is the Singer set: q + 1 members, distinct differences.
  have hcD : (singerSet F g n).card = q + 1 := card_singerSet hn hqF h3 g hg
  have hdD : DistinctDiffs (singerSet F g n) := distinctDiffs_singerSet hn hqF h3 g hg
  -- the two counting bounds, straight from `Counts`.
  have hM : ∀ s : ZMod n,
      ((singerSet F g n).filter (fun k => s + (m : ZMod n) * k ∈ singerSet F g n)).card ≤ m :=
    fun s => Counts.singer_count_pos hn hqF h3 g hg m hM2 (by omega) hmK s
  have hN : ∀ s : ZMod n,
      ((singerSet F g n).filter (fun k => s + -(m : ZMod n) * k ∈ singerSet F g n)).card ≤ 2 * m := by
    intro s
    -- `s + -(↑m) * k` is `s - ↑m * k`, so this is the negative count with shift `s`.
    have hset : (singerSet F g n).filter (fun k => s + -(m : ZMod n) * k ∈ singerSet F g n)
        = (singerSet F g n).filter (fun k => s - (m : ZMod n) * k ∈ singerSet F g n) := by
      refine Finset.filter_congr ?_
      intro x _
      have hz : s + -(m : ZMod n) * x = s - (m : ZMod n) * x := by ring
      simp only [hz]
    rw [hset]
    exact Counts.singer_count_neg hn hqF h3 g hg m (by omega) (by omega) s
  -- the numeric hypothesis in exactly the form `exists_three_sets` wants.
  have hnum' : ∀ a b : ℝ, (q : ℝ) ^ 2 + q ≤ (m : ℝ) * a + (m : ℝ) * q →
      (q : ℝ) ^ 2 + q ≤ ((2 * m : ℕ) : ℝ) * b + ((2 * m : ℕ) : ℝ) * q →
      4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b) := by
    intro a b ha hb
    push_cast at hb ⊢
    exact hnum a b ha hb
  -- three disjoint sets.
  obtain ⟨B, C, hB, hC, hDB, hDC, hBC', cB, cC⟩ :=
    exists_three_sets hn h9 hdD hcD ht m (2 * m) hM hN hnum'
  exact isGreatest_of_sets hn (singerSet F g n) B C hdD hB hC hDB hDC hBC' hcD cB cC

/-- (b) Odd prime powers from 9 on. -/
theorem exact_odd {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (ho : Odd q)
    (h9 : 9 ≤ q) : IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  obtain ⟨F, K, _, _, _, _, _, g, hqF, h3, hg⟩ := exists_fields hq
  refine exact_aux (m := 2) hn hq h9 g hqF h3 hg (Facts.two_unit hn) ?_ ?_ ?_ ?_
  · exact Facts.two_ne_zero_of_odd hqF ho
  · omega
  · omega
  · intro a b ha hb
    -- `↑(2 * 2)` and `((4 : ℕ) : ℝ)` are both just the numeral 4 in ℝ.
    have hb' : (q : ℝ) ^ 2 + q ≤ ((4 : ℕ) : ℝ) * b + ((4 : ℕ) : ℝ) * q := by exact_mod_cast hb
    exact Facts.hnum_odd q h9 a b ha hb'

/-- (c) Powers of 2 from 32 on. -/
theorem exact_even {n q k : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hk : q = 2 ^ k)
    (h32 : 32 ≤ q) : IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  -- Derive `IsPrimePow q` from `hk`: k must be positive, and powers of a prime are prime powers.
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
    omega
  have hq : IsPrimePow q := by rw [hk]; exact Nat.prime_two.isPrimePow.pow hk0
  obtain ⟨F, K, _, _, _, _, _, g, hqF, h3, hg⟩ := exists_fields hq
  refine exact_aux (m := 5) hn hq (by omega) g hqF h3 hg (Facts.five_unit hn hk) ?_ ?_ ?_ ?_
  · exact Facts.five_ne_zero_of_pow hqF hk
  · omega
  · omega
  · intro a b ha hb
    -- `↑(2 * 5)` and `((10 : ℕ) : ℝ)` are both just the numeral 10 in ℝ.
    have hb' : (q : ℝ) ^ 2 + q ≤ ((10 : ℕ) : ℝ) * b + ((10 : ℕ) : ℝ) * q := by exact_mod_cast hb
    exact Facts.hnum_even q h32 a b ha hb'

/-- (d) The final theorem: every prime power q ≥ 5. -/
theorem exact_plane {n q : ℕ} (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (h5 : 5 ≤ q) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) := by
  have hnz : n ≠ 0 := by
    rw [hn]
    omega
  haveI : NeZero n := ⟨hnz⟩
  rcases Facts.prime_power_cases hq h5 with rfl | rfl | rfl | rfl | ⟨ho, h9⟩ | ⟨k, hk, h32⟩
  · -- q = 5: n = 5^2 + 5 + 1 = 31, so this is `exact_31` from stage 1.
    have hq31 : n = 31 := by rw [hn]; norm_num
    subst hq31
    simpa using exact_31
  · -- q = 7: n = 57, which is `exact_57`.
    have hn' : n = 57 := by rw [hn]; norm_num
    subst hn'
    exact exact_57
  · -- q = 8: n = 73, which is `exact_73`.
    have hn' : n = 73 := by rw [hn]; norm_num
    subst hn'
    exact exact_73
  · -- q = 16: n = 273, which is `exact_273`.
    have hn' : n = 273 := by rw [hn]; norm_num
    subst hn'
    exact exact_273
  · -- odd prime powers ≥ 9
    exact exact_odd hn hq ho h9
  · -- powers of 2 ≥ 32
    exact exact_even hn hk h32

end PlaneBox