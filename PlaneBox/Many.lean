import PlaneBox.Strip
import PlaneBox.Wide
import PlaneBox.Family

open Finset Classical

/-!
# Stage 9: every number of layers
-/

namespace PlaneBox

/-- Per-row inequality: `2 q r ≤ r (r - 1) + q (q + 1)` for all naturals. Proved over ℤ by a case
split on `r ≤ q`, then cast back (truncated subtraction handled with `Int.ofNat_sub`). -/
lemma row_ineq {q r : ℕ} : 2 * q * r ≤ r * (r - 1) + q * (q + 1) := by
  have hz : (2 : ℤ) * (q : ℤ) * (r : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) + (q : ℤ) * ((q : ℤ) + 1) := by
    rcases le_total (r : ℤ) (q : ℤ) with hr | hr
    · have hprod : ((q : ℤ) - (r : ℤ)) * ((q : ℤ) + 1 - (r : ℤ)) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have hqr : q ≤ r := by exact_mod_cast hr
      have hsub : ((r - q : ℕ) : ℤ) = (r : ℤ) - (q : ℤ) := Int.ofNat_sub hqr
      nlinarith [mul_self_nonneg ((r : ℤ) - (q : ℤ)), Nat.sub_le r q]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 :=
        Int.ofNat_sub (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr0))
    have hcast : ((2 * q * r : ℕ) : ℤ) ≤ ((r * (r - 1) + q * (q + 1) : ℕ) : ℤ) := by
      push_cast
      rw [hsub]
      exact hz
    exact_mod_cast hcast

/-- (a) A table with `q² + q + 1` rows and `q² + q` columns without a rectangle has at most
`(q² + q)(q + 1)` places. -/
theorem strip_bound {q : ℕ} (P : Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)))
    (hP : RectFree2 P) : P.card ≤ (q ^ 2 + q) * (q + 1) := by
  classical
  -- helper: choose 2 doubled is exact (no division remainder)
  have hch : ∀ r : ℕ, r.choose 2 * 2 = r * (r - 1) := by
    intro r
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (by
      rcases Nat.even_or_odd r with he | ho
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
      · obtain ⟨m, rfl⟩ := ho
        rw [Nat.add_sub_cancel]
        use (2 * m + 1) * m
        ring)
  -- work with n := q^2 + q as an explicit local definition (no `set`, which duplicates hypotheses)
  let n : ℕ := q ^ 2 + q
  -- for each row, the columns used in that row (places are distinct: Prod.snd is injective on a row)
  let fiber : Fin (q ^ 2 + q + 1) → Finset (Fin n) :=
    fun x => (P.filter fun p => p.1 = x).image Prod.snd
  have hfiber_card : ∀ x, (fiber x).card = #{p ∈ P | p.1 = x} := by
    intro x
    calc (fiber x).card
        = ((P.filter fun p => p.1 = x).image Prod.snd).card := rfl
      _ = (P.filter fun p => p.1 = x).card := by
          rw [Finset.card_image_of_injOn]
          intro p hp p' hp' h
          have hp1 : p.1 = x := (Finset.mem_filter.mp hp).2
          have hp1' : p'.1 = x := (Finset.mem_filter.mp hp').2
          exact Prod.ext (hp1.trans hp1'.symm) h
      _ = #{p ∈ P | p.1 = x} := rfl
  -- pairs of columns within rows, as 2-subsets of all columns
  let pairFibers : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin (q ^ 2 + q + 1))).biUnion fun x => (fiber x).powersetCard 2
  have hsub : pairFibers ⊆ powersetCard 2 (univ : Finset (Fin n)) := by
    intro s hs
    rw [mem_biUnion] at hs
    obtain ⟨x, _, hx⟩ := hs
    exact mem_powersetCard.mpr ⟨subset_univ s, (mem_powersetCard.mp hx).2⟩
  have hcard_le : pairFibers.card ≤ n.choose 2 := by
    calc pairFibers.card ≤ (powersetCard 2 (univ : Finset (Fin n))).card := card_le_card hsub
      _ = n.choose 2 := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hn : n = q ^ 2 + q := rfl
  -- disjointness: a shared pair would be a rectangle
  have mem_fiber : ∀ (x : Fin (q ^ 2 + q + 1)) (y : Fin n), y ∈ fiber x →
      ∃ p ∈ P, p.1 = x ∧ p.2 = y := by
    intro x y hy
    rw [mem_image] at hy
    obtain ⟨p, hp, hpy⟩ := hy
    have hp' := (Finset.mem_filter.mp hp)
    exact ⟨p, hp'.1, hp'.2, hpy⟩
  have hdisj : ∀ x₁ x₂ : Fin (q ^ 2 + q + 1), x₁ ≠ x₂ →
      Disjoint ((fiber x₁).powersetCard 2) ((fiber x₂).powersetCard 2) := by
    intro x₁ x₂ hxne
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    obtain ⟨hsub1, hcard⟩ := mem_powersetCard.mp hs₁
    obtain ⟨hsub2, _⟩ := mem_powersetCard.mp hs₂
    obtain ⟨y₁, y₂, hyne, hs_eq⟩ := Finset.card_eq_two.mp hcard
    have hy₁s : y₁ ∈ s := by rw [hs_eq]; simp
    have hy₂s : y₂ ∈ s := by rw [hs_eq]; simp
    obtain ⟨p₁₁, hp₁₁, hx₁₁, hy₁₁⟩ := mem_fiber x₁ y₁ (hsub1 hy₁s)
    obtain ⟨p₁₂, hp₁₂, hx₁₂, hy₁₂⟩ := mem_fiber x₁ y₂ (hsub1 hy₂s)
    obtain ⟨p₂₁, hp₂₁, hx₂₁, hy₂₁⟩ := mem_fiber x₂ y₁ (hsub2 hy₁s)
    obtain ⟨p₂₂, hp₂₂, hx₂₂, hy₂₂⟩ := mem_fiber x₂ y₂ (hsub2 hy₂s)
    have eA : p₁₁ = (x₁, y₁) := Prod.ext hx₁₁ hy₁₁
    have eB : p₁₂ = (x₁, y₂) := Prod.ext hx₁₂ hy₁₂
    have eC : p₂₁ = (x₂, y₁) := Prod.ext hx₂₁ hy₂₁
    have eD : p₂₂ = (x₂, y₂) := Prod.ext hx₂₂ hy₂₂
    have hA : (x₁, y₁) ∈ P := by rw [← eA]; exact hp₁₁
    have hB : (x₁, y₂) ∈ P := by rw [← eB]; exact hp₁₂
    have hC : (x₂, y₁) ∈ P := by rw [← eC]; exact hp₂₁
    have hD : (x₂, y₂) ∈ P := by rw [← eD]; exact hp₂₂
    rcases lt_trichotomy x₁ x₂ with hx | rfl | hx
    · rcases lt_trichotomy y₁ y₂ with hy | rfl | hy
      · exact hP x₁ x₂ y₁ y₂ hx hy ⟨hA, hB, hC, hD⟩
      · exact absurd rfl hyne
      · exact hP x₁ x₂ y₂ y₁ hx hy ⟨hB, hA, hD, hC⟩
    · exact absurd rfl hxne
    · rcases lt_trichotomy y₁ y₂ with hy | rfl | hy
      · exact hP x₂ x₁ y₁ y₂ hx hy ⟨hC, hD, hA, hB⟩
      · exact absurd rfl hyne
      · exact hP x₂ x₁ y₂ y₁ hx hy ⟨hD, hC, hB, hA⟩
  -- sum of C(fiber x, 2) over rows = number of distinct column pairs used
  have hbiU : pairFibers.card =
      ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), ((fiber x).powersetCard 2).card := by
    rw [Finset.card_biUnion]
    exact fun x _ y _ hne => hdisj x y hne
  -- the total bound: Σ_x C(r x, 2) ≤ C(n, 2), where r x = #{p ∈ P | p.1 = x}
  have hsum_choose : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        (#{p ∈ P | p.1 = x}).choose 2 ≤ n.choose 2 := by
    have hterm : ∀ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        (#{p ∈ P | p.1 = x}).choose 2 = ((fiber x).powersetCard 2).card := by
      intro x _; rw [← hfiber_card, ← card_powersetCard]
    calc ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
            (#{p ∈ P | p.1 = x}).choose 2
        = pairFibers.card := by rw [hbiU]; exact sum_congr rfl hterm
      _ ≤ n.choose 2 := hcard_le
  -- total places: each place lies in exactly one row-fibre
  have hrowsum : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), #{p ∈ P | p.1 = x} = P.card := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (f := fun (p : Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)) => p.1)
      (s := P) (t := (univ : Finset (Fin (q ^ 2 + q + 1)))) (fun _ _ => Finset.mem_univ _)
    rw [eq_comm] at hf
    exact hf
  -- Σ_x r_x (r_x - 1) ≤ n(n-1), via doubling of C(r_x,2)
  have hsum_ineq : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        (#{p ∈ P | p.1 = x}) * (#{p ∈ P | p.1 = x} - 1) ≤ n * (n - 1) := by
    have h1 : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
          (#{p ∈ P | p.1 = x}).choose 2 * 2 ≤ n.choose 2 * 2 := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ hsum_choose
    have h2 : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
          (#{p ∈ P | p.1 = x}) * (#{p ∈ P | p.1 = x} - 1)
        = ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
            (#{p ∈ P | p.1 = x}).choose 2 * 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← hch]
    have h3 : n.choose 2 * 2 = n * (n - 1) := hch n
    calc ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
            (#{p ∈ P | p.1 = x}) * (#{p ∈ P | p.1 = x} - 1)
        = ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
            (#{p ∈ P | p.1 = x}).choose 2 * 2 := h2
      _ ≤ n.choose 2 * 2 := h1
      _ = n * (n - 1) := h3
  -- final bound: sum the per-row inequality over all rows
  have hsum_bound :
      2 * q * P.card ≤ ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        ((#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1)) := by
    -- pointwise: 2*q*r_x ≤ r_x(r_x-1) + q(q+1)
    have hrow : ∀ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        2 * q * #{p ∈ P | p.1 = x} ≤
          (#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1) := by
      intro x _; exact row_ineq
    -- sum over rows: Σ 2*q*r_x ≤ Σ (r_x(r_x-1) + q(q+1))
    have hsum_le : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        2 * q * #{p ∈ P | p.1 = x} ≤
      ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        ((#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1)) :=
      sum_le_sum hrow
    have hLHS : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), 2 * q * #{p ∈ P | p.1 = x}
        = 2 * q * ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), #{p ∈ P | p.1 = x} := by
      simp [mul_sum, mul_comm]
    rw [hLHS, hrowsum] at hsum_le; exact hsum_le
  -- RHS ≤ n(n-1) + R·q(q+1)
  have hrhs : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        ((#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1))
      ≤ n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1)) := by
    have hsum_add : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
        ((#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1))
      = ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
            (#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1)
        + ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), q * (q + 1) := by
      rw [sum_add_distrib]
    have hconst : ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))), q * (q + 1)
        = (q ^ 2 + q + 1) * (q * (q + 1)) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
    calc ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
          ((#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1) + q * (q + 1))
        = ∑ x ∈ (univ : Finset (Fin (q ^ 2 + q + 1))),
              (#{p ∈ P | p.1 = x}) * ((#{p ∈ P | p.1 = x}) - 1)
          + (q ^ 2 + q + 1) * (q * (q + 1)) := by rw [hsum_add, hconst]
      _ ≤ n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1)) :=
          Nat.add_le_add_right hsum_ineq _
  -- combine: 2*q*P.card ≤ n(n-1) + (q²+q+1)*q(q+1)
  have hcomb : 2 * q * P.card ≤ n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1)) :=
    le_trans hsum_bound hrhs
  -- rewrite RHS: n(n-1) + (n+1)*n = 2n², and 2n² = (2n)*(q²+q)
  have hnR : q ^ 2 + q + 1 = n + 1 := by rw [hn]
  have hkey : n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1))
      = (2 * n) * (q ^ 2 + q) := by
    rw [hnR, hn]
    cases q with
    | zero => decide
    | succ k => simp; ring
  have hcomb' : 2 * (q * P.card) ≤ (2 * n) * (q ^ 2 + q) := by
    calc 2 * (q * P.card) = 2 * q * P.card := by ring
      _ ≤ n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1)) := hcomb
      _ = (2 * n) * (q ^ 2 + q) := hkey
  -- cancel the factor 2, then n (n ≥ 1 since q > 0)
  have hc2 : 2 * (q * P.card) ≤ 2 * (n * (q ^ 2 + q)) := by
    calc 2 * (q * P.card) = 2 * q * P.card := by ring
      _ ≤ n * (n - 1) + (q ^ 2 + q + 1) * (q * (q + 1)) := hcomb
      _ = (2 * n) * (q ^ 2 + q) := hkey
      _ = 2 * (n * (q ^ 2 + q)) := by ring
  have hc1 : q * P.card ≤ n * (q ^ 2 + q) :=
    Nat.le_of_mul_le_mul_left hc2 (by decide)
  rcases eq_or_ne q 0 with rfl | hq0
  · -- no columns at all when q = 0, so P is empty
    have hP' : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p _; exact Fin.elim0 p.2
    simp [hP']
  · have hgoal : P.card * q ≤ ((q ^ 2 + q) * (q + 1)) * q := by
      calc P.card * q = q * P.card := by ring
        _ ≤ n * (q ^ 2 + q) := hc1
        _ = ((q ^ 2 + q) * (q + 1)) * q := by rw [hn]; cases q <;> ring_nf
    exact Nat.le_of_mul_le_mul_right hgoal (Nat.pos_of_ne_zero hq0)

/-- (b) The main theorem: for a prime power `q`, the simple formula is exact for blocks with `a`
layers, `q² + q + 1` rows and `q² + q` columns if and only if the number of pairs of layers is at
most `q`. -/
theorem many_layers {a q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) :
    IsGreatest (Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) ↔
    a.choose 2 ≤ q := by
  constructor
  · intro hG
    have hrb := room_of_block strip_bound hG.1
    rcases le_or_gt (a.choose 2) q with hc | hc
    · exact hc
    · exfalso
      -- C ≥ q + 1, so (q+1)(q²+q)(q+1) ≤ C(q²+q)(q+1) ≤ (q²+q+1)(q²+q); cancel q²+q > 0.
      have hqpos : 0 < q ^ 2 + q := by
        obtain ⟨p, k, hp, hk, rfl⟩ := hq
        have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
        calc (0 : ℕ) < p ^ k := pow_pos hp'.pos k
          _ ≤ (p ^ k) ^ 2 + p ^ k := Nat.le_add_left _ _
      have hc' : q + 1 ≤ a.choose 2 := Nat.succ_le_of_lt hc
      have h1 : (q + 1) * ((q ^ 2 + q) * (q + 1)) ≤ a.choose 2 * ((q ^ 2 + q) * (q + 1)) :=
        Nat.mul_le_mul_right _ hc'
      have h2 : (q + 1) * ((q ^ 2 + q) * (q + 1)) = (q ^ 2 + q) * (q ^ 2 + 2 * q + 1) := by ring
      rw [h2] at h1
      have hrb' : a.choose 2 * ((q ^ 2 + q) * (q + 1)) ≤ (q ^ 2 + q) * (q ^ 2 + q + 1) :=
        by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hrb
      have h3 : (q ^ 2 + q) * (q ^ 2 + 2 * q + 1) ≤ (q ^ 2 + q) * (q ^ 2 + q + 1) :=
        le_trans h1 hrb'
      have h4 : q ^ 2 + 2 * q + 1 ≤ q ^ 2 + q + 1 := Nat.le_of_mul_le_mul_left h3 hqpos
      have h6 : q ^ 2 + (2 * q + 1) ≤ q ^ 2 + (q + 1) := by simpa [Nat.add_assoc] using h4
      have h5 : 2 * q + 1 ≤ q + 1 := Nat.add_le_add_iff_left.mp h6
      have hq0 : 0 < q := by
        obtain ⟨p, k, hp, hk, rfl⟩ := hq
        exact pow_pos (Nat.prime_iff.mpr hp).pos _
      omega
  · intro hle
    obtain ⟨S0, hdisj0, hrf0, hcard0⟩ := strip_tables hq
    -- C(a,2) ≤ q: read the tables off the first C(a,2) indices, as in exact_of_tables.
    obtain ⟨D, hd, hp⟩ := pairs_of_family (α := Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)))
      (fun k => S0 (Fin.castLE hle k))
    have hb : (q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1)) ∈
        Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q) := by
      have hdisj : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (D i j) (D k l) := by
        intro i j k l hij hkl hne
        obtain ⟨m, m', hmne, hdij, hdks⟩ := hp i j k l hij hkl hne
        rw [hdij, hdks]
        refine hdisj0 _ _ ?_
        intro hc; exact hmne (Fin.castLE_injective hle hc)
      have hrf : ∀ i j, i < j → RectFree2 (D i j) := by
        intro i j hij
        obtain ⟨m, hm⟩ := hd i j hij
        rw [hm]
        exact hrf0 _
      have hcard : ∀ i j, i < j → (D i j).card = (q ^ 2 + q) * (q + 1) := by
        intro i j hij
        obtain ⟨m, hm⟩ := hd i j hij
        rw [hm]
        exact hcard0 _
      exact block_of_tables ha D hdisj hrf hcard
    refine ⟨hb, fun s hs => ?_⟩
    obtain ⟨S', hSn, hSc⟩ := hs
    have hcl := card_le_tables strip_bound S' hSn
    rw [hSc] at hcl
    exact hcl

/-- (c) Blocks with two equal sides: the formula is at most `C(a,2) (q + 1)` too high. -/
theorem many_layers_square {a n q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) (hn : n = q ^ 2 + q + 1)
    (h : a.choose 2 ≤ q) :
    n ^ 2 + a.choose 2 * ((n - 1) * (q + 1)) ∈ Sizes3 a n n ∧
    ∀ s ∈ Sizes3 a n n, s ≤ n ^ 2 + a.choose 2 * (n * (q + 1)) := by
  subst hn
  have hle : a.choose 2 ≤ q := h
  obtain ⟨S0, hdisj0, hrf0, hcard0⟩ := strip_tables hq
  -- C(a,2) ≤ q: read the tables off the first C(a,2) indices, each widened to one more column.
  obtain ⟨D, hd, hp⟩ := pairs_of_family
    (α := Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q + 1)))
    (fun k => widen (S0 (Fin.castLE hle k)))
  have hdisj : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (D i j) (D k l) := by
    intro i j k l hij hkl hne
    obtain ⟨m, m', hmne, hdij, hdks⟩ := hp i j k l hij hkl hne
    rw [hdij, hdks]
    exact disjoint_widen _ _ (hdisj0 _ _ fun hc => hmne (Fin.castLE_injective hle hc))
  have hrf : ∀ i j, i < j → RectFree2 (D i j) := by
    intro i j hij
    obtain ⟨m, hm⟩ := hd i j hij
    rw [hm]
    exact rectFree_widen _ (hrf0 _)
  have hcard : ∀ i j, i < j → (D i j).card = (q ^ 2 + q) * (q + 1) := by
    intro i j hij
    obtain ⟨m, hm⟩ := hd i j hij
    rw [hm, card_widen]
    exact hcard0 _
  have hb' := block_of_tables ha D hdisj hrf hcard
  refine ⟨?_, fun s hs => ?_⟩
  · -- the widened tables give n² + C(a,2)·(q+1)(q²+q); rewrite into the goal form.
    have heq : (q ^ 2 + q + 1) ^ 2 + a.choose 2 * ((q ^ 2 + q + 1 - 1) * (q + 1))
        = (q ^ 2 + q + 1) * (q ^ 2 + q + 1) + a.choose 2 * ((q ^ 2 + q) * (q + 1)) := by
      rw [show q ^ 2 + q + 1 - 1 = q ^ 2 + q from Nat.add_sub_cancel _ _]
      ring
    rw [heq]
    exact hb'
  · obtain ⟨S', hSn, hSc⟩ := hs
    rw [← hSc]
    exact card_le_plane rfl S' hSn

end PlaneBox
