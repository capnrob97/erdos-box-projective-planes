import PlaneBox.Given

/-!
# Stage 3: three disjoint sets from one set with different differences
-/

namespace PlaneBox

open Finset

/-- Bridge: `DistinctDiffs` is exactly `Facts.UniqueDiff`. -/
lemma uniqueDiff_of_distinctDiffs {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : DistinctDiffs D) : Facts.UniqueDiff D := by
  intro a ha b hb c d hc hd hne hcd
  rcases hD a ha b hb c d hc hd hcd with hab | ⟨hac, hbd⟩
  · exact absurd hab hne
  · exact ⟨hac, hbd⟩

/-- (a) Multiplying by a unit and moving keeps the differences different, and the size. -/
theorem distinctDiffs_affine {n : ℕ} [NeZero n] {D : Finset (ZMod n)} (hD : DistinctDiffs D)
    {t : ZMod n} (ht : IsUnit t) (s : ZMod n) :
    DistinctDiffs (D.image (fun x => t * x + s)) ∧ (D.image (fun x => t * x + s)).card = D.card := by
  have hinj : Function.Injective (fun x => t * x + s) := by
    intro x y hxy
    have h1 : t * x = t * y := by
      apply_fun (· - s) at hxy
      simpa using hxy
    exact ht.mul_left_cancel h1
  refine ⟨?_, Finset.card_image_of_injective _ hinj⟩
  intro a' ha' b' hb' c' hc' d' hd' heq'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd'
  have hxy : t * (x - y) = t * (u - v) := by linear_combination heq'
  rcases hD x hx y hy u hu v hv (ht.mul_left_cancel hxy) with hab | ⟨hxu, hyv⟩
  · left; exact congrArg (fun z => t * z + s) hab
  · right; exact ⟨congrArg (fun z => t * z + s) hxu,
      congrArg (fun z => t * z + s) hyv⟩

/-- Helper for (b): the image of D under x ↦ -t * x has q + 1 members. -/
lemma negMul_image_card {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {t : ZMod n}
    (ht : IsUnit t) : (D.image (fun x => -t * x)).card = D.card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  exact ht.neg.mul_left_cancel hxy

/-- Helper for (b): the image of a DistinctDiffs set under x ↦ -t * x is again DistinctDiffs. -/
lemma distinctDiffs_negMul_image {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    (hD : DistinctDiffs D) {t : ZMod n} (ht : IsUnit t) :
    DistinctDiffs (D.image (fun x => -t * x)) := by
  have hf : (fun x => -t * x + 0) = (fun x => -t * x) := by funext x; ring
  have h := (distinctDiffs_affine hD ht.neg 0).1
  rwa [hf] at h

/-- (b) If no shift has more than M hits, then many shifts have none. -/
theorem many_empty_shifts {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) {D : Finset (ZMod n)}
    (hD : DistinctDiffs D) (hc : D.card = q + 1) {t : ZMod n} (ht : IsUnit t) (M : ℕ)
    (hM : ∀ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ≤ M) :
    q ^ 2 + q ≤ M * (Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D)).card + M * q := by
  -- E is the image of D under x ↦ t * x.
  set E := D.image (fun x => t * x) with hEdef
  have hinj : Function.Injective (fun x => t * x) := fun _ _ hxy => ht.mul_left_cancel hxy
  have hEcard : E.card = q + 1 := by rw [hEdef]; exact (Finset.card_image_of_injective _ hinj).trans hc
  -- Reindexing helper: sum over shifts s equals sum over r = -s.
  have hreind (g : ZMod n → ℕ) :
      ∑ s : ZMod n, g (-s) = ∑ r : ZMod n, g r := by
    apply Finset.sum_bij (fun (s : ZMod n) _ => -s)
    · intro s _; exact Finset.mem_univ _
    · intro s₁ s₂ _ _ h; simpa using h
    · intro r _; exact ⟨-r, Finset.mem_univ _, by simp⟩
    · intro s _; rfl
  -- The count for shift s equals the shifted count for E at -s.
  have hf (s : ZMod n) :
      (D.filter (fun k => s + t * k ∈ D)).card =
        (E.filter (fun x => x - (-s) ∈ D)).card := by
    apply Finset.card_bij (fun (k : ZMod n) _ => t * k)
    · intro k hk
      have h1 : k ∈ D := (Finset.mem_filter.mp hk).1
      have h2 : s + t * k ∈ D := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h1, ?_⟩
      show t * k - -s ∈ D
      have heq : t * k - -s = s + t * k := by ring
      rw [heq]
      exact h2
    · intro k₁ hk₁ k₂ hk₂ heq
      exact ht.mul_left_cancel heq
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      refine ⟨k, ?_, rfl⟩
      have h3 : t * k - -s ∈ D := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hk, ?_⟩
      show s + t * k ∈ D
      have heq : s + t * k = t * k - -s := by ring
      rw [heq]
      exact h3
  -- Sum of f over all shifts.
  have h1 : ∑ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card = Fintype.card (ZMod n) + q := by
    calc ∑ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card
        = ∑ s : ZMod n, (E.filter (fun x => x - (-s) ∈ D)).card :=
            Finset.sum_congr rfl fun _ _ => hf _
      _ = ∑ r : ZMod n, (E.filter (fun x => x - r ∈ D)).card :=
            hreind (fun r => (E.filter (fun x => x - r ∈ D)).card)
      _ = E.card * D.card := Facts.sum_card_shift E D
      _ = Fintype.card (ZMod n) + q := by
          have hFn : Fintype.card (ZMod n) = n := by simp
          rw [hEcard, hc, hFn, hn]
          ring
  -- Sum of f² over all shifts.
  have h2 : ∑ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ^ 2 =
      Fintype.card (ZMod n) + 2 * q + q ^ 2 := by
    calc ∑ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ^ 2
        = ∑ s : ZMod n, (E.filter (fun x => x - (-s) ∈ D)).card ^ 2 :=
            Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (hf _)
      _ = ∑ r : ZMod n, (E.filter (fun x => x - r ∈ D)).card ^ 2 :=
            hreind (fun r => ((E.filter (fun x => x - r ∈ D)).card) ^ 2)
      _ = (((E ×ˢ E) ×ˢ (D ×ˢ D)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card :=
            Facts.sum_sq_shift E D
      _ = n + 2 * q + q ^ 2 :=
            Facts.card_quads hn E D (uniqueDiff_of_distinctDiffs hD) hEcard hc
      _ = Fintype.card (ZMod n) + 2 * q + q ^ 2 := by
          have hFn : Fintype.card (ZMod n) = n := by simp
          rw [hFn]
  -- Now apply many_zeros, then bridge the zero-count forms.
  have hz := Facts.many_zeros
    (fun s => (D.filter (fun k => s + t * k ∈ D)).card) M q hM h1 h2
  have hiff (s : ZMod n) :
      ((D.filter (fun k => s + t * k ∈ D)).card = 0) ↔ (∀ k ∈ D, s + t * k ∉ D) := by
    constructor
    · intro hz k hk hmem
      have hle : (D.filter (fun k => s + t * k ∈ D)).card ≥ 1 :=
        calc (D.filter (fun k => s + t * k ∈ D)).card
            ≥ ({k} : Finset (ZMod n)).card :=
              Finset.card_le_card (Finset.singleton_subset_iff.mpr
                (Finset.mem_filter.mpr ⟨hk, hmem⟩))
          _ = 1 := by simp
      rw [hz] at hle
      exact Nat.not_succ_le_zero 0 hle
    · intro hall
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact hall _ (Finset.mem_filter.mp hx).1 ((Finset.mem_filter.mp hx).2)
  have hbridge : (Finset.univ.filter (fun s : ZMod n =>
        (D.filter (fun k => s + t * k ∈ D)).card = 0)).card
      = (Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D)).card := by
    have hset : (Finset.univ.filter (fun s : ZMod n =>
          (D.filter (fun k => s + t * k ∈ D)).card = 0))
        = Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D) :=
      Finset.filter_congr fun _ _ => hiff _
    rw [hset]

  have heq : M * (Finset.univ.filter (fun i =>
        (D.filter (fun k => i + t * k ∈ D)).card = 0)).card + M * q
      = M * (Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D)).card + M * q := by
    rw [hbridge]
  rwa [heq] at hz

/-- (c) Two large sets have members s and t whose sum is not a sum of two members of D. -/
theorem exists_not_sum {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : 9 ≤ q)
    {D : Finset (ZMod n)} (hD : DistinctDiffs D) (hc : D.card = q + 1) (S T : Finset (ZMod n))
    (hw : 4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (S.card * T.card)) :
    ∃ s ∈ S, ∃ t ∈ T, ∀ x ∈ D, s + t - x ∉ D := by
  -- n is odd.
  have ho : Odd n := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨2 * k ^ 2 + k, by subst hk; rw [hn]; ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by subst hk; rw [hn]; ring⟩
  have hDu : Facts.UniqueDiff D := uniqueDiff_of_distinctDiffs hD
  -- E is the set of doubles 2 * x with x in D.
  set E := D.image (fun x => ((2 : ℕ) : ZMod n) * x) with hEdef
  have hinj2 : Function.Injective (fun x : ZMod n => ((2 : ℕ) : ZMod n) * x) :=
    Facts.double_injective ho
  -- Assume for contradiction that every pair has a hit.
  by_contra hbad
  push_neg at hbad
  have hSTN : S.Nonempty ∧ T.Nonempty := by
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos S.card with h0 | hp
      · rw [Finset.card_eq_zero] at h0
        subst h0
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hw
        have hpos : (0 : ℝ) ≤ 4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) := by positivity
        linarith
      · exact Finset.card_pos.mp hp
    · rcases Nat.eq_zero_or_pos T.card with h0 | hp
      · rw [Finset.card_eq_zero] at h0
        subst h0
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hw
        have hpos : (0 : ℝ) ≤ 4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) := by positivity
        linarith
      · exact Finset.card_pos.mp hp
  -- Pointwise: for each pair r = s + t, e(r) + ind_E(r) = 2.
  have hpair (s : ZMod n) (hs : s ∈ S) (t : ZMod n) (ht : t ∈ T) :
      ((D.filter (fun x => s + t - x ∈ D)).card : ℝ)
        + (if s + t ∈ E then 1 else 0 : ℝ) = 2 := by
    obtain ⟨x, hx, hmem⟩ := hbad s hs t ht
    have hle1 : 1 ≤ (D.filter (fun x => s + t - x ∈ D)).card := by
      calc (1 : ℕ)
          = ({x} : Finset (ZMod n)).card := by simp
        _ ≤ (D.filter (fun x => s + t - x ∈ D)).card :=
            Finset.card_le_card (Finset.singleton_subset_iff.mpr
              (Finset.mem_filter.mpr ⟨hx, hmem⟩))
    have hle2 : (D.filter (fun x => s + t - x ∈ D)).card ≤ 2 :=
      Facts.card_reflect_le_two D hDu (s + t)
    by_cases hc1 : (D.filter (fun x => s + t - x ∈ D)).card = 1
    · -- card = 1: r is a double, so r ∈ E; indicator is 1.
      have hind : (if s + t ∈ E then (1 : ℝ) else 0) = 1 := by
        apply if_pos
        show s + t ∈ D.image (fun x => ((2 : ℕ) : ZMod n) * x)
        obtain ⟨y, hy, hxy⟩ := Facts.S_card_one_is_double D hDu (s + t) hc1
        exact Finset.mem_image.mpr ⟨y, hy, by rw [hxy]; push_cast; ring⟩
      have hcast : ((D.filter (fun x => s + t - x ∈ D)).card : ℝ) = 1 := by
        rw [hc1]
        simp
      rw [hind, hcast]
      norm_num
    · -- card ≠ 1: then card = 2 and r ∉ E; indicator is 0.
      have hcard2 : (D.filter (fun x => s + t - x ∈ D)).card = 2 := by omega
      have hind : (if s + t ∈ E then (1 : ℝ) else 0) = 0 := by
        apply if_neg
        intro hinE
        rw [hEdef] at hinE
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hinE
        have hc1' : (Facts.S D (((2 : ℕ) : ZMod n) * y)).card = 1 :=
          Facts.S_double_has_card_one ho D hDu y hy
        have hEq : Facts.S D (((2 : ℕ) : ZMod n) * y)
            = D.filter (fun x => s + t - x ∈ D) := by
          apply Finset.ext; intro z
          simp only [Facts.S, Finset.mem_filter]
          constructor
          · intro hz
            have hgoal : s + t - z ∈ D := by
              have hz'' : ((2 : ℕ) : ZMod n) * y - z ∈ D := hz.2
              have hexpr : s + t - z = ((2 : ℕ) : ZMod n) * y - z := by rw [hxy]
              exact hexpr ▸ hz''
            exact ⟨hz.1, hgoal⟩
          · intro hz
            have hgoal : ((2 : ℕ) : ZMod n) * y - z ∈ D := by
              have hexpr : ((2 : ℕ) : ZMod n) * y - z = s + t - z := by rw [hxy]
              exact hexpr ▸ hz.2
            exact ⟨hz.1, hgoal⟩
        rw [hEq] at hc1'
        omega
      have hcast : ((D.filter (fun x => s + t - x ∈ D)).card : ℝ) = 2 := by
        rw [hcard2]
        simp
      rw [hind, hcast]
      norm_num
  -- Sum over all pairs: u + p = 2 * w.
  have hsumE : ∑ s ∈ S, ∑ t ∈ T, (if s + t ∈ E then (1 : ℝ) else 0)
      = ∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ) := by
    calc ∑ s ∈ S, ∑ t ∈ T, (if s + t ∈ E then (1 : ℝ) else 0)
        = ∑ t ∈ T, ∑ s ∈ S, (if s + t ∈ E then (1 : ℝ) else 0) := Finset.sum_comm
      _ = ∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ) := by
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.card_filter]
          push_cast
          rfl
  have hsum2 : (∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
      + (∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
        = 2 * (S.card * T.card : ℝ) := by
    have h1 : (∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
        + (∑ s ∈ S, ∑ t ∈ T, (if s + t ∈ E then (1 : ℝ) else 0))
          = ∑ s ∈ S, ∑ t ∈ T,
            (((D.filter (fun x => s + t - x ∈ D)).card : ℝ)
              + (if s + t ∈ E then (1 : ℝ) else 0)) := by
      simp only [Finset.sum_add_distrib]
    have h2 : (∑ s ∈ S, ∑ t ∈ T,
          (((D.filter (fun x => s + t - x ∈ D)).card : ℝ)
            + (if s + t ∈ E then (1 : ℝ) else 0)))
        = ∑ s ∈ S, ∑ t ∈ T, (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro t ht
      exact hpair s hs t ht
    have h3 : (∑ s ∈ S, ∑ t ∈ T, (2 : ℝ)) = 2 * (S.card * T.card : ℝ) := by
      have e1 (u : ZMod n) : (∑ v ∈ T, (2 : ℝ)) = ((T.card : ℕ) : ℝ) * 2 := by
        rw [Finset.sum_const]; simp
      calc (∑ s ∈ S, ∑ t ∈ T, (2 : ℝ))
          = ∑ u ∈ S, (((T.card : ℕ) : ℝ) * 2) := Finset.sum_congr rfl (fun u _ => e1 u)
        _ = S.card • (((T.card : ℕ) : ℝ) * 2) := by rw [Finset.sum_const]
        _ = ((S.card : ℕ) : ℝ) * ((((T.card : ℕ) : ℝ) * 2)) := by rw [nsmul_eq_mul]
        _ = 2 * (S.card * T.card : ℝ) := by push_cast; ring
    calc (∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
        + (∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
        = (∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
          + (∑ s ∈ S, ∑ t ∈ T, (if s + t ∈ E then (1 : ℝ) else 0)) := by
            rw [hsumE]
      _ = ∑ s ∈ S, ∑ t ∈ T,
          (((D.filter (fun x => s + t - x ∈ D)).card : ℝ)
            + (if s + t ∈ E then (1 : ℝ) else 0)) := h1
      _ = ∑ s ∈ S, ∑ t ∈ T, (2 : ℝ) := h2
      _ = 2 * (S.card * T.card : ℝ) := h3
  -- Now the three given facts give the contradiction.
  have hu : ((∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
      - ((q : ℝ) + 1) ^ 2 * (S.card : ℝ) * (T.card : ℝ) / (((q : ℝ) ^ 2 + q + 1))) ^ 2
      ≤ (q : ℝ) ^ 2 * (S.card : ℝ) * (T.card : ℝ) := by
    have h0 := Facts.reflect_dev hn S T D hDu hc
    have hden : ((q : ℝ) ^ 2 + (q : ℝ) + 1) = (n : ℝ) := by
      have h1 : ((q ^ 2 + q + 1 : ℕ) : ℝ) = (n : ℝ) := congrArg _ hn.symm
      push_cast at h1; exact_mod_cast h1
    rw [← hden] at h0
    exact_mod_cast h0
  -- final_numbers instantiates with a grouped product; bridge the association.
  have hu' : ((∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
      - ((q : ℝ) + 1) ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) / (((q : ℝ) ^ 2 + q + 1))) ^ 2
      ≤ (q : ℝ) ^ 2 * ((S.card : ℝ) * (T.card : ℝ)) := by
    have h := hu; ring_nf at h ⊢; exact h
  have hp : ((∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
      - ((q : ℝ) + 1) * (S.card : ℝ) * (T.card : ℝ) / (((q : ℝ) ^ 2 + q + 1))) ^ 2
      ≤ (q : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
    have hEdu : Facts.UniqueDiff E := by
      obtain ⟨hdd, _⟩ := distinctDiffs_affine hD (by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_two_left]
        exact ho) 0
      have hfun2 : (fun x : ZMod n => ((2 : ℕ) : ZMod n) * x + 0)
          = (fun x : ZMod n => ((2 : ℕ) : ZMod n) * x) := by
        funext x; ring
      rw [hEdef, ← hfun2]
      exact uniqueDiff_of_distinctDiffs hdd
    have hEcard : E.card = q + 1 := by
      calc E.card = D.card := Finset.card_image_of_injective _ hinj2
        _ = q + 1 := hc
    have h0 := Facts.member_dev hn S T E hEdu hEcard
    have hden : ((q : ℝ) ^ 2 + (q : ℝ) + 1) = (n : ℝ) := by
      have h1 : ((q ^ 2 + q + 1 : ℕ) : ℝ) = (n : ℝ) := congrArg _ hn.symm
      push_cast at h1; exact_mod_cast h1
    rw [← hden] at h0
    exact_mod_cast h0
  have hp' : ((∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ))
      - ((q : ℝ) + 1) * ((S.card : ℝ) * (T.card : ℝ)) / (((q : ℝ) ^ 2 + q + 1))) ^ 2
      ≤ (q : ℝ) * ((S.card : ℝ) * (T.card : ℝ)) := by
    have h := hp; ring_nf at h ⊢; exact h
  have hfinal := Facts.final_numbers (q : ℝ) (S.card * T.card : ℝ)
    (∑ s ∈ S, ∑ t ∈ T, ((D.filter (fun x => s + t - x ∈ D)).card : ℝ))
    (∑ t ∈ T, ((S.filter (fun s => s + t ∈ E)).card : ℝ)) (by exact_mod_cast hq)
    (by
      have hs : 0 < S.card := (Finset.card_pos).mpr hSTN.1
      have ht' : 0 < T.card := (Finset.card_pos).mpr hSTN.2
      positivity) hu' hp' hw
  linarith [hsum2]

/-- (d) Three disjoint sets: D itself, t D + s, and r - D. -/
theorem exists_three_sets {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : 9 ≤ q)
    {D : Finset (ZMod n)} (hD : DistinctDiffs D) (hc : D.card = q + 1) {t : ZMod n} (ht : IsUnit t)
    (M N : ℕ) (hM : ∀ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ≤ M)
    (hN : ∀ s : ZMod n, (D.filter (fun k => s + -t * k ∈ D)).card ≤ N)
    (hnum : ∀ a b : ℝ, (q : ℝ) ^ 2 + q ≤ M * a + M * q → (q : ℝ) ^ 2 + q ≤ N * b + N * q →
      4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b)) :
    ∃ B C : Finset (ZMod n), DistinctDiffs B ∧ DistinctDiffs C ∧ Disjoint D B ∧ Disjoint D C
      ∧ Disjoint B C ∧ B.card = q + 1 ∧ C.card = q + 1 := by
  -- S: shifts s with no hits for t; T: shifts s with no hits for -t.
  set S := Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D) with hSdef
  set T := Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + -t * k ∉ D) with hTdef
  have hb1 : q ^ 2 + q ≤ M * S.card + M * q := by
    have h := many_empty_shifts hn hD hc ht M hM
    rwa [← hSdef] at h
  have hb2 : q ^ 2 + q ≤ N * T.card + N * q := by
    have h := many_empty_shifts hn hD hc ht.neg N hN
    rwa [← hTdef] at h
  have ha : (q : ℝ) ^ 2 + q ≤ (M : ℝ) * (S.card : ℝ) + M * q := by exact_mod_cast hb1
  have hc' : (q : ℝ) ^ 2 + q ≤ (N : ℝ) * (T.card : ℝ) + N * q := by exact_mod_cast hb2
  -- The numeric hypothesis for (c): the product S.card * T.card must be cast to reals.
  have hw : 4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (S.card * T.card) := by
    have h0 := hnum _ _ ha hc'
    push_cast at h0
    exact h0
  obtain ⟨s, hsS, s', hs'T, hns⟩ := exists_not_sum hn hq hD hc S T hw
  -- B = t * D + s (part (a) with t and shift s).
  have hab : DistinctDiffs (D.image (fun x => t * x + s)) ∧
      (D.image (fun x => t * x + s)).card = q + 1 := by
    obtain ⟨h1, h2⟩ := distinctDiffs_affine hD ht s
    exact ⟨h1, h2.trans hc⟩
  -- C = (s + s') - D (part (a) with unit -1).
  have hneg : IsUnit (-1 : ZMod n) := by simp
  obtain ⟨hdiffC0, hcardC0⟩ := distinctDiffs_affine hD hneg (s + s')
  have hfun : (fun x : ZMod n => (-1 : ZMod n) * x + (s + s')) = (fun y => (s + s') - y) := by
    funext y; ring
  have hdiffC : DistinctDiffs (D.image (fun y => (s + s') - y)) := by
    rw [← hfun]; exact hdiffC0
  have hsN : ∀ k ∈ D, s + t * k ∉ D := (Finset.mem_filter.mp hsS).2
  have hsTN : ∀ k ∈ D, s' + -t * k ∉ D := (Finset.mem_filter.mp hs'T).2
  refine ⟨D.image (fun x => t * x + s), D.image (fun y => (s + s') - y), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hab.1
  · -- DistinctDiffs C.
    exact hdiffC
  · -- D and B are disjoint: s has no hits for t.
    rw [Finset.disjoint_left]
    intro z hz hb
    obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hb
    have hz' : s + t * k = z := by linear_combination hkz
    exact hsN k hk (hz' ▸ hz)
  · -- D and C are disjoint: r = s + s' is not a sum of two members of D.
    rw [Finset.disjoint_left]
    intro z hz hc''
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hc''
    have hgoal : s + s' - y ∈ D := by rw [hyz]; exact hz
    exact hns y hy hgoal
  · -- B and C are disjoint: tk + s = r - y gives y = s' - tk, and then s + t*y = s + s' - tk.
    rw [Finset.disjoint_left]
    intro z hb hc''
    obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hb
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hc''
    have hmem : s' + -t * k ∈ D := by
      have heq : s' + -t * k = y := by linear_combination hyz - hkz
      rw [heq]; exact hy
    exact hsTN k hk hmem
  · -- card B.
    exact hab.2
  · -- card C.
    have h : (D.image (fun y => (s + s') - y)).card = D.card := by
      rw [← hfun]; exact hcardC0
    exact h.trans hc
end PlaneBox
