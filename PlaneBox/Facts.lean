import PlaneBox.Defs

/-!
# Counting facts for sets with different differences

Proved by Floyd and Bonnie, checked by Claude.
-/

namespace PlaneBox.Facts

/-- Every difference different from 0 comes from at most one pair of D. -/
def UniqueDiff {n : ℕ} (D : Finset (ZMod n)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a - b = c - d → a = c ∧ b = d

/-- At most two elements of D have a partner in D with sum r. -/
theorem card_reflect_le_two {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (hD : UniqueDiff D) (r : ZMod n) :
    (D.filter (fun x => r - x ∈ D)).card ≤ 2 := by
  set S := D.filter (fun x => r - x ∈ D)
  by_cases hne : S.Nonempty
  · obtain ⟨x, hxS⟩ := hne
    have hx_in_D : x ∈ D := (Finset.mem_filter.mp hxS).1
    have hrx_in_D : r - x ∈ D := (Finset.mem_filter.mp hxS).2
    have hsub : S ⊆ ({x, r - x} : Finset (ZMod n)) := by
      intro y hy
      by_cases hyx : y = x
      · rw [hyx]
        simp [Finset.mem_insert, Finset.mem_singleton]
      · have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
        have hry_in_D : r - y ∈ D := (Finset.mem_filter.mp hy).2
        have hdiff : x - y = (r - y) - (r - x) := by ring
        have hcon : x = r - y ∧ y = r - x :=
          hD x hx_in_D y hyD (r - y) hry_in_D (r - x) hrx_in_D (Ne.symm hyx) hdiff
        rw [hcon.2]
        simp [Finset.mem_insert, Finset.mem_singleton]
    calc S.card
        ≤ (({x, r - x} : Finset (ZMod n))).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
  · have hempty : S = ∅ := by
      by_contra h
      exact hne (Finset.nonempty_iff_ne_empty.mpr h)
    rw [hempty]
    simp

/-- Moving E to every place, the numbers of common elements with D add up to |D| * |E|. -/
theorem sum_card_shift {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
    ∑ s : ZMod n, (D.filter (fun x => x - s ∈ E)).card = D.card * E.card := by
  have hE (x : ZMod n) : (∑ s : ZMod n, if x - s ∈ E then 1 else 0 : ℕ) = E.card := by
    set S := Finset.univ.filter (fun s => x - s ∈ E)
    have hImg : Finset.image ((Equiv.subLeft x) : ZMod n → ZMod n) S = E := by
      apply Finset.ext_iff.2
      intro t
      constructor
      · intro ht
        obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp ht
        rw [← hst, Equiv.subLeft_apply]
        exact (Finset.mem_filter.mp hs).2
      · intro ht
        refine Finset.mem_image.mpr ⟨x - t, ?_, ?_⟩
        · apply Finset.mem_filter.2
          constructor
          · simp
          · rw [sub_sub_self x t]
            exact ht
        · simp [Equiv.subLeft_apply]
    have hCard : S.card = (Finset.image ((Equiv.subLeft x) : ZMod n → ZMod n) S).card :=
      (Finset.card_image_of_injective _ (Equiv.subLeft x).injective).symm
    calc (∑ s : ZMod n, if x - s ∈ E then 1 else 0 : ℕ)
        = S.card := by
          rw [show S = Finset.univ.filter (fun s => x - s ∈ E) from rfl, Finset.card_filter]
        _ = (Finset.image ((Equiv.subLeft x) : ZMod n → ZMod n) S).card := hCard
        _ = E.card := by rw [hImg]
  calc ∑ s : ZMod n, (D.filter (fun x => x - s ∈ E)).card
      = ∑ s : ZMod n, ∑ x ∈ D, if x - s ∈ E then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.card_filter]
      _ = ∑ x ∈ D, ∑ s : ZMod n, if x - s ∈ E then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ x ∈ D, E.card := by
        apply Finset.sum_congr rfl
        intro x _
        exact hE x
      _ = D.card * E.card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]

/-- One index at a time: for 0 ≤ a ≤ M, a^2 + M ≤ (M+1)*a, plus M more if a = 0.
    If a = 0 both sides equal M; if 1 ≤ a ≤ M this is exactly (a-1)*(M-a) ≥ 0. -/
lemma one_bound {a M : ℕ} (ha : a ≤ M) :
    a ^ 2 + M ≤ (M + 1) * a + (if a = 0 then M else 0) := by
  split_ifs with hz
  · -- a = 0: both sides are M
    subst hz
    omega
  · -- a ≠ 0, hence 1 ≤ a ≤ M
    have ha1 : 1 ≤ a := by omega
    nlinarith [ha, ha1]

/-- Numbers from 0 to M with a large sum of squares: many of them must be 0. -/
theorem many_zeros {ι : Type*} [Fintype ι] (f : ι → ℕ) (M q : ℕ) (hM : ∀ i, f i ≤ M)
    (h1 : ∑ i, f i = Fintype.card ι + q)
    (h2 : ∑ i, f i ^ 2 = Fintype.card ι + 2 * q + q ^ 2) :
    q ^ 2 + q ≤ M * (Finset.univ.filter (fun i => f i = 0)).card + M * q := by
  -- One bound per index, then sum over all indices.
  have h_sum : ∑ i, (f i ^ 2 + M) ≤ ∑ i, ((M + 1) * f i + (if f i = 0 then M else 0)) :=
    Finset.sum_le_sum (fun i _ => one_bound (hM i))
  -- Left side: ∑ f i^2 + M * |ι|.
  have hL : ∑ i, (f i ^ 2 + M) = (∑ i, f i ^ 2) + Fintype.card ι * M := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  -- The sum of (M if f i = 0 else 0) is M times the number of zeros.
  have h_zeros : ∑ i, (if f i = 0 then M else 0) =
      (Finset.univ.filter (fun i => f i = 0)).card * M := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp [add_zero]
  -- Right side: (M+1) * ∑ f i + M * |zeros|.
  have hR : ∑ i, ((M + 1) * f i + (if f i = 0 then M else 0)) =
      (M + 1) * ∑ i, f i + (Finset.univ.filter (fun i => f i = 0)).card * M := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, h_zeros]
  -- Substitute h1, h2 and close.
  rw [hL, hR, h2, h1] at h_sum
  nlinarith

/-- If D has q + 1 elements and n = q^2 + q + 1, then every r different from 0 is a difference of D. -/
theorem every_diff {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (D : Finset (ZMod n))
    (hD : UniqueDiff D) (hc : D.card = q + 1) (r : ZMod n) (hr : r ≠ 0) :
    ∃ a ∈ D, ∃ b ∈ D, a - b = r := by
  let S := D.offDiag
  let f : (ZMod n × ZMod n) → ZMod n := fun p => p.1 - p.2
  have hS : S.card = (q + 1) * q := by
    rw [Finset.offDiag_card, hc]
    have h : (q + 1) * (q + 1) = (q + 1) + (q + 1) * q := by ring
    rw [h, Nat.add_sub_cancel_left]
  have hInjOn : Set.InjOn f (↑S) := by
    intro x₁ hx₁ x₂ hx₂ h
    have h₁ := Finset.mem_offDiag.mp hx₁
    have h₂ := Finset.mem_offDiag.mp hx₂
    have h' := hD x₁.1 h₁.1 x₁.2 h₁.2.1 x₂.1 h₂.1 x₂.2 h₂.2.1 h₁.2.2 h
    exact Prod.ext h'.1 h'.2
  have hCard : (Finset.image f S).card = (q + 1) * q := by
    rw [Finset.card_image_of_injOn hInjOn, hS]
  let T := (Finset.univ : Finset (ZMod n)).erase 0
  have hSub : Finset.image f S ⊆ T := by
    rintro x hx
    rw [Finset.mem_erase]
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    have hf : f p = p.1 - p.2 := rfl
    have hab : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    constructor
    · intro h
      rw [sub_eq_zero] at h
      exact hab h
    · rw [hf]
      exact Finset.mem_univ _
  have hT : T.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod n)), Finset.card_univ, ZMod.card]
  have hN : n - 1 = (q + 1) * q := by
    rw [hn, Nat.add_sub_cancel_right]
    ring
  have hEq : Finset.image f S = T :=
    Finset.eq_of_subset_of_card_le hSub (le_of_eq (by rw [hT, hN, hCard]))
  have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩
  have hr' : r ∈ Finset.image f S := by
    rw [hEq]
    exact hrT
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr'
  have hf : f p = p.1 - p.2 := rfl
  have haD : p.1 ∈ D := Finset.mem_offDiag.mp hp |>.1
  have hbD : p.2 ∈ D := Finset.mem_offDiag.mp hp |>.2.1
  exact ⟨p.1, haD, p.2, hbD, hf.symm⟩

/-- The pairs of E with difference 0. -/
theorem card_pairs_zero {n : ℕ} [NeZero n] (E : Finset (ZMod n)) :
    ((E ×ˢ E).filter (fun p => (0 : ZMod n) = p.1 - p.2)).card = E.card := by
  have h1 : (E ×ˢ E).filter (fun p => (0 : ZMod n) = p.1 - p.2) = E.diag := by
    ext p
    rw [Finset.mem_filter, Finset.diag_eq_filter]
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hz⟩
      exact ⟨⟨hp1, hp2⟩, sub_eq_zero.mp hz.symm⟩
    · rintro ⟨⟨hp1, hp2⟩, heq⟩
      exact ⟨⟨hp1, hp2⟩, (sub_eq_zero.mpr heq).symm⟩
  rw [h1]
  exact Finset.diag_card E

/-- The pairs of E with a given difference r, not 0. -/
theorem card_pairs_ne {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (E : Finset (ZMod n))
    (hE : UniqueDiff E) (hc : E.card = q + 1) (r : ZMod n) (hr : r ≠ 0) :
    ((E ×ˢ E).filter (fun p => r = p.1 - p.2)).card = 1 := by
  obtain ⟨a, haE, b, hbE, hab⟩ : ∃ a ∈ E, ∃ b ∈ E, a - b = r :=
    every_diff hn E hE hc r hr
  have hne : a ≠ b := by
    intro h
    rw [h, sub_self] at hab
    exact hr hab.symm
  have huniq (c d : ZMod n) (hcE : c ∈ E) (hdE : d ∈ E) (hcd : r = c - d) : a = c ∧ b = d :=
    hE a haE b hbE c hcE d hdE hne (hab.trans hcd)
  have hset : (E ×ˢ E).filter (fun p => r = p.1 - p.2) = {(a, b)} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hz⟩
      have hc : a = p.1 ∧ b = p.2 := huniq p.1 p.2 hp1 hp2 hz
      exact Prod.ext hc.1.symm hc.2.symm
    · rintro h
      subst h
      exact ⟨⟨haE, hbE⟩, hab.symm⟩
  rw [hset]
  exact Finset.card_eq_one.mpr ⟨(a, b), rfl⟩

/- Counting only: (a ×ˢ b).card is the sum of b's cardinality over a. -/
theorem quads_sum {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
    (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card
      = ∑ d ∈ D ×ˢ D, ((E ×ˢ E).filter (fun p => d.1 - d.2 = p.1 - p.2)).card := by
  -- left side, as a double sum of indicator functions
  have hL : (∑ d ∈ D ×ˢ D, ∑ e ∈ E ×ˢ E, (if d.1 - d.2 = e.1 - e.2 then 1 else 0))
      = (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card := by
    conv =>
      rhs
      rw [Finset.card_filter]
      rw [Finset.sum_product]
  -- right side, as the same double sum
  have hR : ∑ d ∈ D ×ˢ D, ((E ×ˢ E).filter (fun p => d.1 - d.2 = p.1 - p.2)).card
      = ∑ d ∈ D ×ˢ D, ∑ e ∈ E ×ˢ E, (if d.1 - d.2 = e.1 - e.2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.card_filter]
  exact hL.symm.trans hR.symm

/- n = q^2 + q + 1: the diagonal pairs of D each give q + 1 (card_pairs_zero),
   every other pair gives 1 (card_pairs_ne); there are q + 1 of the first kind
   and (q + 1) * q of the second. -/
theorem card_quads {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (D E : Finset (ZMod n))
    (hE : UniqueDiff E) (hDc : D.card = q + 1) (hEc : E.card = q + 1) :
    (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card
      = n + 2 * q + q ^ 2 := by
  rw [quads_sum D E]
  -- inner count: q + 1 for diagonal d (difference 0), 1 for every other d
  have h4 : ∑ d ∈ D ×ˢ D, ((E ×ˢ E).filter (fun p => d.1 - d.2 = p.1 - p.2)).card
      = ∑ d ∈ D ×ˢ D, (if d.1 = d.2 then q + 1 else 1) := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdd : d.1 = d.2
    · have h0 : d.1 - d.2 = 0 := by rw [hdd, sub_self]
      rw [h0, card_pairs_zero E, hEc]
      simp [hdd]
    · have hnr : d.1 - d.2 ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        exact hdd h
      rw [card_pairs_ne hn E hE hEc (d.1 - d.2) hnr]
      simp [hdd]
  rw [h4]
  have h5 : ∑ d ∈ D ×ˢ D, (if d.1 = d.2 then q + 1 else 1)
      = ∑ d ∈ D ×ˢ D, (1 + (if d.1 = d.2 then q else 0)) := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdd : d.1 = d.2
    · simp [hdd]
      ring
    · simp [hdd]
  rw [h5, Finset.sum_add_distrib]
  have h7 : ∑ d ∈ D ×ˢ D, (if d.1 = d.2 then q else 0) = ∑ d ∈ D.diag, q := by
    rw [Finset.sum_ite (fun _ => q) (fun _ => 0)]
    have hzero : (∑ d ∈ (D ×ˢ D).filter (fun d => d.1 ≠ d.2), 0) = 0 := by
      rw [Finset.sum_const]
      simp
    rw [hzero, add_zero]
    rw [← Finset.diag_eq_filter]
  have hP : ∑ d ∈ D ×ˢ D, 1 = (q + 1) * (q + 1) := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_product, hDc]
    ring
  have hQ : ∑ d ∈ D ×ˢ D, (if d.1 = d.2 then q else 0) = (q + 1) * q := by
    rw [h7, Finset.sum_const, Nat.nsmul_eq_mul, Finset.diag_card, hDc]
  rw [hP, hQ]
  rw [hn]
  ring

/-- The same count for any set S in place of D. -/
theorem quads_any {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (S E : Finset (ZMod n))
    (hE : UniqueDiff E) (hEc : E.card = q + 1) :
    (((S ×ˢ S) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card
      = q * S.card + S.card ^ 2 := by
  rw [quads_sum S E]
  -- inner count: q + 1 for diagonal d (difference 0), 1 for every other d
  have h4 : ∑ d ∈ S ×ˢ S, ((E ×ˢ E).filter (fun p => d.1 - d.2 = p.1 - p.2)).card
      = ∑ d ∈ S ×ˢ S, (if d.1 = d.2 then q + 1 else 1) := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdd : d.1 = d.2
    · have h0 : d.1 - d.2 = 0 := by rw [hdd, sub_self]
      rw [h0, card_pairs_zero E, hEc]
      simp [hdd]
    · have hnr : d.1 - d.2 ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        exact hdd h
      rw [card_pairs_ne hn E hE hEc (d.1 - d.2) hnr]
      simp [hdd]
  rw [h4]
  have h5 : ∑ d ∈ S ×ˢ S, (if d.1 = d.2 then q + 1 else 1)
      = ∑ d ∈ S ×ˢ S, (1 + (if d.1 = d.2 then q else 0)) := by
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdd : d.1 = d.2
    · simp [hdd]
      ring
    · simp [hdd]
  rw [h5, Finset.sum_add_distrib]
  have h7 : ∑ d ∈ S ×ˢ S, (if d.1 = d.2 then q else 0) = ∑ d ∈ S.diag, q := by
    rw [Finset.sum_ite (fun _ => q) (fun _ => 0)]
    have hzero : (∑ d ∈ (S ×ˢ S).filter (fun d => d.1 ≠ d.2), 0) = 0 := by
      rw [Finset.sum_const]
      simp
    rw [hzero, add_zero]
    rw [← Finset.diag_eq_filter]
  have hP : ∑ d ∈ S ×ˢ S, 1 = S.card * S.card := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_product]
    ring
  have hQ : ∑ d ∈ S ×ˢ S, (if d.1 = d.2 then q else 0) = S.card * q := by
    rw [h7, Finset.sum_const, Nat.nsmul_eq_mul, Finset.diag_card]
  rw [hP, hQ]
  ring

/-- Numbers with a known sum and a known sum of squares: they stay close to their average. -/
theorem dev_sq {ι : Type*} [Fintype ι] (g : ι → ℝ) (q m : ℝ) (hq : 0 ≤ q)
    (hn : (Fintype.card ι : ℝ) = q ^ 2 + q + 1)
    (h1 : ∑ i, g i = (q + 1) * m) (h2 : ∑ i, g i ^ 2 = q * m + m ^ 2) :
    ∑ i, (g i - (q + 1) * m / Fintype.card ι) ^ 2 ≤ q * m := by
  have hNpos : 0 < (q ^ 2 + q + 1 : ℝ) := by nlinarith [sq_nonneg (q + 1 / 2)]
  let c := (q + 1) * m / (Fintype.card ι : ℝ)
  have havg : (q + 1) * m / Fintype.card ι = c := by
    simp [c, hn]
  have opened : ∑ i, (g i - c) ^ 2 =
      ∑ i, g i ^ 2 - 2 * c * ∑ i, g i + (Fintype.card ι : ℝ) * c ^ 2 := by
    calc
      ∑ i, (g i - c) ^ 2 = ∑ i, (g i ^ 2 - 2 * c * g i + c ^ 2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i, g i ^ 2 - ∑ i, 2 * c * g i) + ∑ i, c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, g i ^ 2 - 2 * c * ∑ i, g i) + ∑ i, c ^ 2 := by
        rw [Finset.mul_sum]
      _ = ∑ i, g i ^ 2 - 2 * c * ∑ i, g i + (Fintype.card ι : ℝ) * c ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [show (∑ i, (g i - (q + 1) * m / Fintype.card ι) ^ 2) = ∑ i, (g i - c) ^ 2 from
      by simp [havg, c]]
  rw [opened, h2, h1]
  simp [c, hn]
  field_simp [hNpos]
  ring_nf
  nlinarith [sq_nonneg m, hq]

/-- Two such lists together: the sum of the products is close to what the averages give. -/
theorem dev_mul {ι : Type*} [Fintype ι] (g h : ι → ℝ) (a b s t : ℝ)
    (hg : ∑ i, (g i - a) ^ 2 ≤ s) (hh : ∑ i, (h i - b) ^ 2 ≤ t) :
    (∑ i, (g i - a) * (h i - b)) ^ 2 ≤ s * t := by
  have cs : (∑ i, (g i - a) * (h i - b)) ^ 2 ≤
      (∑ i, (g i - a) ^ 2) * (∑ i, (h i - b) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => g i - a) (fun i => h i - b)
  have hx0 : 0 ≤ ∑ i, (g i - a) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hy0 : 0 ≤ ∑ i, (h i - b) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc
    (∑ i, (g i - a) * (h i - b)) ^ 2
        ≤ (∑ i, (g i - a) ^ 2) * (∑ i, (h i - b) ^ 2) := cs
    _ ≤ s * (∑ i, (h i - b) ^ 2) := mul_le_mul_of_nonneg_right hg hy0
    _ ≤ s * t := mul_le_mul_of_nonneg_left hh (le_trans hx0 hg)

section
open Finset

/-- Lemma: |S|^2 = |S × S| (product cardinality). -/
lemma sq_card_product {α : Type*} [DecidableEq α] (S : Finset α) :
  S.card ^ 2 = (S ×ˢ S).card := by
  rw [sq, ←card_product]

/-- Lemma: For shift s, we can rewrite the square as a filtered product card. -/
lemma step_a {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
  (∑ s : ZMod n, (D.filter (fun x => x - s ∈ E)).card ^ 2 : ℕ) =
  (∑ s : ZMod n, ((D ×ˢ D).filter (fun p => p.1 - s ∈ E ∧ p.2 - s ∈ E)).card : ℕ) := by
  apply Finset.sum_congr rfl
  intro s hs
  have h1 : (D.filter (fun x => x - s ∈ E)).card ^ 2 =
          ((D.filter (fun x => x - s ∈ E)) ×ˢ (D.filter (fun x => x - s ∈ E))).card := by
    rw [sq_card_product]
  rw [h1]
  have h2 : (D.filter (fun x => x - s ∈ E)) ×ˢ (D.filter (fun x => x - s ∈ E)) =
          (D ×ˢ D).filter (fun p => p.1 - s ∈ E ∧ p.2 - s ∈ E) := by
    ext p
    simp [mem_product, mem_filter, and_assoc, and_left_comm]
  rw [h2]

/-- Map s ↦ (x-s, x'-s) gives card_shifts_le. -/
lemma card_shifts_le {n : ℕ} [NeZero n] (E : Finset (ZMod n)) (x x' : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun s => x - s ∈ E ∧ x' - s ∈ E)).card ≤
      ((E ×ˢ E).filter (fun p => x - x' = p.1 - p.2)).card := by
  apply Finset.card_le_card_of_injOn (fun s => (x - s, x' - s))
  · intro s hs
    simp only [Finset.mem_product, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ⊢
    refine' ⟨hs, _⟩
    ring
  · intro s₁ hs₁ s₂ hs₂ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at *
    have : x - s₁ = x - s₂ := by simpa using (Prod.ext_iff.1 h).1
    simpa using this

/-- Map p ↦ x - p.1 gives card_shifts_ge. -/
lemma card_shifts_ge {n : ℕ} [NeZero n] (E : Finset (ZMod n)) (x x' : ZMod n) :
    ((E ×ˢ E).filter (fun p => x - x' = p.1 - p.2)).card ≤
      ((Finset.univ : Finset (ZMod n)).filter (fun s => x - s ∈ E ∧ x' - s ∈ E)).card := by
  apply Finset.card_le_card_of_injOn (fun p => x - p.1)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    refine' ⟨_, _⟩
    · have : x - (x - p.1) = p.1 := by ring
      rw [this]
      exact hp.1.1
    · have : x' - (x - p.1) = p.2 := by
        have hdiff : x - x' = p.1 - p.2 := hp.2
        linear_combination -hdiff
      rw [this]
      exact hp.1.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at *
    have h₁ : p₁.1 = p₂.1 := by simpa using h
    have h₂ : p₁.2 = p₂.2 := by
      have : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
        rw [← hp₁.2, hp₂.2]
      have : p₂.1 - p₁.2 = p₂.1 - p₂.2 := by
        rw [h₁] at this
        exact this
      linear_combination -this
    exact Prod.ext h₁ h₂

/-- For one pair x, x': the shifts s with both x - s and x' - s in E belong to the pairs of E with the same difference. -/
theorem card_shifts {n : ℕ} [NeZero n] (E : Finset (ZMod n)) (x x' : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).filter (fun s => x - s ∈ E ∧ x' - s ∈ E)).card =
      ((E ×ˢ E).filter (fun p => x - x' = p.1 - p.2)).card := by
  apply le_antisymm
  · exact card_shifts_le E x x'
  · exact card_shifts_ge E x x'

/-- Left side: sum of squares = sum over pairs in D×D of shifted-overlap cards. -/
lemma left_eq {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
  (∑ s : ZMod n, (D.filter (fun x => x - s ∈ E)).card ^ 2) =
  (∑ p ∈ D ×ˢ D, (Finset.univ.filter (fun s => p.1 - s ∈ E ∧ p.2 - s ∈ E)).card) := by
  calc
    _ = ∑ s : ZMod n, ((D ×ˢ D).filter (fun p => p.1 - s ∈ E ∧ p.2 - s ∈ E)).card := by
      rw [step_a D E]
    _ = ∑ s : ZMod n, ∑ p ∈ D ×ˢ D, if p.1 - s ∈ E ∧ p.2 - s ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_filter]
    _ = ∑ p ∈ D ×ˢ D, ∑ s : ZMod n, if p.1 - s ∈ E ∧ p.2 - s ∈ E then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ p ∈ D ×ˢ D, (Finset.univ.filter (fun s => p.1 - s ∈ E ∧ p.2 - s ∈ E)).card := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.card_filter]

/-- Right side: product-filter card = sum over pairs in D×D of matched-difference cards. -/
lemma right_eq {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
  (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card =
  (∑ p ∈ D ×ˢ D, ((E ×ˢ E).filter (fun q => p.1 - p.2 = q.1 - q.2)).card) := by
  calc
    _ = ∑ p ∈ (D ×ˢ D) ×ˢ (E ×ˢ E), if p.1.1 - p.1.2 = p.2.1 - p.2.2 then 1 else 0 := by
      rw [Finset.card_filter]
    _ = ∑ p ∈ D ×ˢ D, ∑ q ∈ E ×ˢ E, if p.1 - p.2 = q.1 - q.2 then 1 else 0 := by
      rw [Finset.sum_product]
    _ = ∑ p ∈ D ×ˢ D, ((E ×ˢ E).filter (fun q => p.1 - p.2 = q.1 - q.2)).card := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.card_filter]

/-- The squares of the numbers of common elements, added up over all shifts, count the pairs of equal differences. -/
theorem sum_sq_shift {n : ℕ} [NeZero n] (D E : Finset (ZMod n)) :
    ∑ s : ZMod n, (D.filter (fun x => x - s ∈ E)).card ^ 2 =
      (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card := by
  calc
    _ = ∑ p ∈ D ×ˢ D, (Finset.univ.filter (fun s => p.1 - s ∈ E ∧ p.2 - s ∈ E)).card := by
      exact left_eq D E
    _ = ∑ p ∈ D ×ˢ D, ((E ×ˢ E).filter (fun q => p.1 - p.2 = q.1 - q.2)).card := by
      apply Finset.sum_congr rfl
      intro p _
      rw [card_shifts E p.1 p.2]
    _ = (((D ×ˢ D) ×ˢ (E ×ˢ E)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card := by
      rw [← right_eq D E]

end

/-- For fixed r and D, S(r) = {x ∈ D | r - x ∈ D}. -/
def S {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (r : ZMod n) : Finset (ZMod n) :=
  D.filter (fun x => r - x ∈ D)

/-- Lemma 1: If S(r) has exactly one element, r is a double 2*x. -/
lemma S_card_one_is_double {n : ℕ} [NeZero n] (D : Finset (ZMod n))
    (_hD : UniqueDiff D) (r : ZMod n)
    (hS : (S D r).card = 1) :
    ∃ x ∈ D, r = 2 * x := by
  obtain ⟨a, hS_a⟩ := (Finset.card_eq_one.1 hS)
  have a_in_S : a ∈ S D r := by rw [hS_a]; simp
  simp only [S, Finset.mem_filter] at a_in_S
  have a_in_D : a ∈ D := a_in_S.1
  have ar_in_D : r - a ∈ D := a_in_S.2
  have rma_in_S : (r - a) ∈ S D r := by
    simp only [S, Finset.mem_filter]
    refine' ⟨ar_in_D, _⟩
    have ring_eq : (r - (r - a) : ZMod n) = a := by ring
    rw [ring_eq]
    exact a_in_D
  have diff_eq : r - a = a := by
    rw [hS_a] at rma_in_S
    simpa using rma_in_S
  have r_eq : r = 2 * a := by
    have hr : r = (r - a) + a := by ring
    rw [hr, diff_eq]
    simp [two_mul]
  exact ⟨a, a_in_D, r_eq⟩

/-- Lemma 2: If r = 2*x with x in D, then S(r) has card = 1. -/
lemma S_double_has_card_one {n : ℕ} [NeZero n] (_hn : Odd n)
    (D : Finset (ZMod n)) (hD : UniqueDiff D) (x : ZMod n) (hx : x ∈ D) :
    (S D (2 * x)).card = 1 := by
  have x_in_S : x ∈ S D (2 * x) := by
    simp only [S, Finset.mem_filter]
    refine' ⟨hx, _⟩
    have : (2 * x - x : ZMod n) = x := by ring
    rw [this]
    exact hx
  have h_singleton : S D (2 * x) = {x} := by
    refine' Finset.eq_singleton_iff_unique_mem.mpr ⟨x_in_S, ?_⟩
    intro y hy
    simp only [S, Finset.mem_filter] at hy
    have yD : y ∈ D := hy.1
    have ryD : (2 * x - y : ZMod n) ∈ D := hy.2
    have hdiff : x - y = (2 * x - y) - x := by ring
    by_cases xy : x = y
    · exact xy.symm
    · have res : x = (2 * x - y : ZMod n) ∧ y = x :=
        hD x hx y yD (2 * x - y) ryD x hx xy hdiff
      exact res.2
  rw [h_singleton]
  simp

/-- Lemma 3: For odd n, x ↦ 2*x is injective on ZMod n. -/
lemma double_injective {n : ℕ} [NeZero n] (hn : Odd n) :
    Function.Injective (fun x : ZMod n => (2 : ZMod n) * x) := by
  intro a b h2eq
  simp at h2eq
  have h_diff_zero : (a - b : ZMod n) = 0 := by
    have h2 : 2 * (a - b) = (0 : ZMod n) := by
      have r : 2 * (a - b) = 2 * a - 2 * b := by ring_nf
      rw [r, h2eq]
      simp
    have tw : 2 * (a - b) = (a - b) + (a - b) := by simp [two_mul]
    rw [tw] at h2
    have iff_lemma : (a - b) + (a - b) = 0 ↔ a - b = 0 :=
      ZMod.add_self_eq_zero_iff_eq_zero hn
    have h_lemma : (a - b) + (a - b) = 0 → a - b = 0 := by
      rw [iff_lemma]
      intro h
      exact h
    exact h_lemma h2
  exact (sub_eq_zero.1 h_diff_zero)

/-- For odd n, the numbers r that are a sum of two members of D in exactly one way are the doubles of the members of D. -/
theorem card_reflect_one {n : ℕ} [NeZero n] (hn : Odd n) (D : Finset (ZMod n)) (hD : UniqueDiff D) :
    ((Finset.univ : Finset (ZMod n)).filter
      (fun r => (D.filter (fun x => r - x ∈ D)).card = 1)).card = D.card := by
  have h_main :
    (Finset.univ : Finset (ZMod n)).filter (fun r => (D.filter (fun x => r - x ∈ D)).card = 1) =
    D.image (fun (x : ZMod n) => (2 : ZMod n) * x) := by
    apply Finset.ext
    intro r
    constructor
    · -- Forward: if (S D r).card = 1 then r = 2 * x for some x in D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hr
      obtain ⟨x, xD, r_eq⟩ := S_card_one_is_double D hD r hr
      rw [Finset.mem_image]
      exact ⟨x, xD, r_eq.symm⟩
    · -- Backward: if r = 2 * x with x ∈ D, then (S D r).card = 1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hr
      rw [Finset.mem_image] at hr
      obtain ⟨x, xD, rfl⟩ := hr
      have h_scard : ({x_1 ∈ D | (2 : ZMod n) * x - x_1 ∈ D} : Finset (ZMod n)).card = 1 := by
        rw [Finset.card_filter]
        simpa [S] using S_double_has_card_one hn D hD x xD
      simpa [S] using h_scard
  rw [h_main]
  rw [Finset.card_image_of_injOn]
  · apply (double_injective hn).injOn

/-- If e takes only the values 0, 1, 2: count the r with value 0 and with value 1. -/
theorem count_zero_one {n : ℕ} [NeZero n] (e : ZMod n → ℕ) (he : ∀ r, e r ≤ 2) :
    2 * (Finset.univ.filter (fun r => e r = 0)).card + (Finset.univ.filter (fun r => e r = 1)).card
      + (∑ r : ZMod n, e r) = 2 * n := by
  -- Each r: 2*(if e r=0 then 1 else 0) + (if e r=1 then 1 else 0) + e r = 2
  have h_pointwise : ∀ r : ZMod n,
      2 * (if e r = 0 then 1 else 0 : ℕ) + (if e r = 1 then 1 else 0) + e r = 2 := by
    intro r
    have hb : e r ≤ 2 := he r
    have : e r = 0 ∨ e r = 1 ∨ e r = 2 := by omega
    rcases this with (h | h | h) <;> simp [h]
  -- Rewrite filter cards as indicator sums
  have hz : (Finset.univ.filter (fun r => e r = 0)).card =
      ∑ r : ZMod n, (if e r = 0 then 1 else 0 : ℕ) := by
    rw [Finset.card_filter]
  have ho : (Finset.univ.filter (fun r => e r = 1)).card =
      ∑ r : ZMod n, (if e r = 1 then 1 else 0 : ℕ) := by
    rw [Finset.card_filter]
  rw [hz, ho]
  -- Pull scalar 2 into first sum
  rw [Finset.mul_sum]
  -- Now: (∑(2*ite0) + ∑(ite1)) + ∑e = 2*n
  -- Combine ∑f + ∑g → ∑(f+g) using reverse of sum_add_distrib
  rw [← Finset.sum_add_distrib]
  -- Now: ∑(2*ite0 + ite1) + ∑e = 2*n
  rw [← Finset.sum_add_distrib]
  -- Now: ∑(2*ite0 + ite1 + e) = 2*n
  -- Pointwise: integrand = 2
  rw [Finset.sum_congr rfl (fun r _ => h_pointwise r)]
  -- ∑ 2 = 2 * card_univ = 2 * n
  rw [Finset.sum_const]
  simp [ZMod.card]
  ring

/-- All sums x + y with x and y in D: there are D.card ^ 2 of them, counted over their value r. -/
theorem sum_card_reflect {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    (∑ r : ZMod n, (D.filter (fun x => r - x ∈ D)).card) = D.card ^ 2 := by
  have h1 : ∑ r : ZMod n, (D.filter (fun x => r - x ∈ D)).card
      = ∑ r : ZMod n, ∑ x ∈ D, if r - x ∈ D then 1 else (0 : ℕ) := by
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_filter]
  rw [h1]
  rw [Finset.sum_comm]
  have h_inner : ∀ x ∈ D, (∑ r : ZMod n, if r - x ∈ D then (1 : ℕ) else 0) = D.card := by
    intro x hx
    have h_equiv : (∑ r : ZMod n, if r - x ∈ D then (1 : ℕ) else 0) =
                  (∑ z : ZMod n, if z ∈ D then (1 : ℕ) else 0) := by
      rw [Fintype.sum_equiv (Equiv.subRight x)]
      simp
    rw [h_equiv]
    have : (∑ z : ZMod n, if z ∈ D then 1 else 0) =
           (Finset.univ.filter (fun z => z ∈ D)).card := by
      rw [← Finset.card_filter]
    rw [this]
    simp
  simp only [Finset.sum_congr rfl h_inner]
  simp
  rw [← Nat.pow_two]

/-- The number of r that are never a sum, from the number of r that are a sum exactly once. -/
theorem zero_of_one {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (D : Finset (ZMod n))
    (hc : D.card = q + 1)
    (h2 : ∀ r : ZMod n, (D.filter (fun x => r - x ∈ D)).card ≤ 2)
    (h1 : ((Finset.univ : Finset (ZMod n)).filter
      (fun r => (D.filter (fun x => r - x ∈ D)).card = 1)).card = D.card) :
    2 * ((Finset.univ : Finset (ZMod n)).filter
      (fun r => (D.filter (fun x => r - x ∈ D)).card = 0)).card + q = q ^ 2 := by
  let e : ZMod n → ℕ := fun r => (D.filter (fun x => r - x ∈ D)).card
  have h_count : 2 * (Finset.univ.filter (fun r => e r = 0)).card
      + (Finset.univ.filter (fun r => e r = 1)).card
      + (∑ r : ZMod n, e r) = 2 * n := count_zero_one e h2
  have h_sum : (∑ r : ZMod n, e r) = (q + 1) ^ 2 := by
    have : ∑ r : ZMod n, e r = (∑ r : ZMod n, (D.filter (fun x => r - x ∈ D)).card) := rfl
    rw [this, sum_card_reflect, hc]
  have h_one : (Finset.univ.filter (fun r => e r = 1)).card = q + 1 := by
    rw [h1, hc]
  dsimp only [e] at h_count
  rw [h_sum, h_one] at h_count
  simp [hn] at h_count ⊢
  ring_nf at h_count ⊢
  omega

theorem card_reflect_zero {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (D : Finset (ZMod n))
    (hD : UniqueDiff D) (hc : D.card = q + 1) :
    2 * ((Finset.univ : Finset (ZMod n)).filter
      (fun r => (D.filter (fun x => r - x ∈ D)).card = 0)).card + q = q ^ 2 := by
  have ho : Odd n := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨2 * k ^ 2 + k, by subst hk; rw [hn]; ring⟩
    · exact ⟨2 * k ^ 2 + 3 * k + 1, by subst hk; rw [hn]; ring⟩
  exact zero_of_one hn D hc (card_reflect_le_two D hD) (card_reflect_one ho D hD)

/-- For fixed s and t: the match x = s - r, r = s - x. -/
theorem conv_one {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (s t : ZMod n) :
  (D.filter (fun x => s + t - x ∈ D)).card
    = ((Finset.univ : Finset (ZMod n)).filter (fun r => s - r ∈ D ∧ t + r ∈ D)).card := by
  apply Finset.card_equiv (Equiv.subLeft s)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subLeft_apply]
  have h₁ : s - (s - x) = x := by ring
  have h₂ : t + (s - x) = s + t - x := by ring
  rw [h₁, h₂]

/-- For one r, the product of counts equals the double sum. -/
lemma conv_one_r {n : ℕ} [NeZero n] (D S T : Finset (ZMod n)) (r : ZMod n) :
  (S.filter (fun s => s - r ∈ D)).card * (T.filter (fun t => t + r ∈ D)).card
    = ∑ s ∈ S, ∑ t ∈ T, (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0) := by
  rw [Finset.card_filter, Finset.card_filter]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h₁ : s - r ∈ D <;> by_cases h₂ : t + r ∈ D <;> simp [h₁, h₂]

/-- For each (s, t), the card over r equals an indicator sum. -/
lemma h_card_lemma {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (s t : ZMod n) :
  ((Finset.univ : Finset (ZMod n)).filter (fun r => s - r ∈ D ∧ t + r ∈ D)).card
    = ∑ r ∈ (Finset.univ : Finset (ZMod n)), (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0) := by
  rw [Finset.card_filter]

/-- Count the triples (s, t, r) one r at a time. -/
theorem conv_two {n : ℕ} [NeZero n] (D S T : Finset (ZMod n)) :
  (∑ s ∈ S, ∑ t ∈ T, ((Finset.univ : Finset (ZMod n)).filter (fun r => s - r ∈ D ∧ t + r ∈ D)).card)
    = ∑ r : ZMod n, (S.filter (fun s => s - r ∈ D)).card * (T.filter (fun t => t + r ∈ D)).card := by
  -- Step 1: replace each card with its indicator sum
  have step1 : (∑ s ∈ S, ∑ t ∈ T, ((Finset.univ : Finset (ZMod n)).filter (fun r => s - r ∈ D ∧ t + r ∈ D)).card)
      = ∑ s ∈ S, ∑ t ∈ T, (∑ r ∈ (Finset.univ : Finset (ZMod n)), (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
    := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => h_card_lemma D _ _
  rw [step1]
  -- Step 2: swap t and r inside each s
  have step2 : ∑ s ∈ S, ∑ t ∈ T, (∑ r ∈ (Finset.univ : Finset (ZMod n)), (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
      = ∑ s ∈ S, ∑ r ∈ (Finset.univ : Finset (ZMod n)), (∑ t ∈ T, (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
    := Finset.sum_congr rfl fun s _ => Finset.sum_comm
  rw [step2]
  -- Step 3: swap s and r on the outside
  have step3 : ∑ s ∈ S, ∑ r ∈ (Finset.univ : Finset (ZMod n)), (∑ t ∈ T, (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
      = ∑ r ∈ (Finset.univ : Finset (ZMod n)), ∑ s ∈ S, (∑ t ∈ T, (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
    := Finset.sum_comm
  rw [step3]
  -- Step 4: inner double sum is the product
  have step4 : ∑ r ∈ (Finset.univ : Finset (ZMod n)), ∑ s ∈ S, (∑ t ∈ T, (if s - r ∈ D ∧ t + r ∈ D then (1 : ℕ) else 0))
      = ∑ r : ZMod n, (S.filter (fun s => s - r ∈ D)).card * (T.filter (fun t => t + r ∈ D)).card
    := Finset.sum_congr rfl fun r _ => (conv_one_r D S T r).symm
  rw [step4]

theorem conv_sum {n : ℕ} [NeZero n] (D S T : Finset (ZMod n)) :
  (∑ s ∈ S, ∑ t ∈ T, (D.filter (fun x => s + t - x ∈ D)).card)
    = ∑ r : ZMod n, (S.filter (fun s => s - r ∈ D)).card * (T.filter (fun t => t + r ∈ D)).card := by
  rw [← conv_two]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => conv_one D s t

/-! Your two lemmas. -/
/-- The numbers of s in S with s - r in D stay close to their average. -/
theorem shift_dev {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (S D : Finset (ZMod n))
    (hD : UniqueDiff D) (hc : D.card = q + 1) :
    ∑ r : ZMod n, (((S.filter (fun s => s - r ∈ D)).card : ℝ) - (q + 1) * S.card / n) ^ 2
      ≤ (q : ℝ) * S.card := by
  have h1_nat : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card : ℕ) = (q + 1) * S.card := by
    have : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card : ℕ) = S.card * D.card := by
      simpa using sum_card_shift S D
    rw [this]
    rw [hc]
    <;> ring

  have h2_nat : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card ^ 2 : ℕ)
      = q * S.card + S.card ^ 2 := by
    have : (∑ s : ZMod n, (S.filter (fun x => x - s ∈ D)).card ^ 2 : ℕ)
        = (((S ×ˢ S) ×ˢ (D ×ˢ D)).filter (fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2)).card := by
      simpa using sum_sq_shift S D
    rw [this]
    simpa using quads_any hn S D hD hc

  let g : ZMod n → ℝ := fun r => ((S.filter (fun s => s - r ∈ D)).card : ℝ)
  have h1_real : (∑ r : ZMod n, g r) = (q + 1 : ℝ) * S.card := by
    dsimp only [g]
    exact_mod_cast h1_nat
  have h2_real : (∑ r : ZMod n, g r ^ 2) = (q : ℝ) * S.card + S.card ^ 2 := by
    dsimp only [g]
    exact_mod_cast h2_nat
  have hn_real : (Fintype.card (ZMod n) : ℝ) = (q : ℝ) ^ 2 + q + 1 := by
    rw [show (Fintype.card (ZMod n) : ℝ) = (n : ℝ) by exact_mod_cast ZMod.card n]
    exact_mod_cast hn

  have hdev := dev_sq g (q : ℝ) (S.card : ℝ) (by positivity) hn_real h1_real h2_real
  dsimp only [g] at hdev
  simpa [ZMod.card] using hdev

/-- The same with t + r in the place of s - r. -/
theorem shift_dev_add {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (T D : Finset (ZMod n))
    (hD : UniqueDiff D) (hc : D.card = q + 1) :
    ∑ r : ZMod n, (((T.filter (fun t => t + r ∈ D)).card : ℝ) - (q + 1) * T.card / n) ^ 2
      ≤ (q : ℝ) * T.card := by
  have h := shift_dev hn T D hD hc
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n))] at h
  simpa [sub_neg_eq_add] using h

end PlaneBox.Facts
