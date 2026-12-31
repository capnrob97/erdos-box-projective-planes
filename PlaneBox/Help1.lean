import Mathlib

/-! # Helpers for stage 1 (not frozen) -/

namespace PlaneBox

open Finset Classical

variable {ι : Type*}

/-- Cauchy–Schwarz over ℕ: `(∑ f)² ≤ #s * ∑ f²`. -/
lemma cauchy_schwarz_nat (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ #s * ∑ i ∈ s, f i ^ 2 := by
  have h : (∑ i ∈ s, (f i : ℝ)) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, (f i : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact_mod_cast h

/-- The quadratic estimate behind the KST bound: if `m^2 ≤ n*m + n^2*(n-1)` and
`n = q^2+q+1` with `n ≥ 1`, then `m ≤ n*(q+1)`. -/
lemma kst_quadratic {n q m : ℕ} (hn1 : 1 ≤ n) (hn : n = q ^ 2 + q + 1)
    (h : m ^ 2 ≤ n * m + n ^ 2 * (n - 1)) : m ≤ n * (q + 1) := by
  -- Move everything to ℤ, where subtraction is safe.
  have hc : (m:ℤ) ^ 2 ≤ (n:ℤ) * (m:ℤ) + ((n:ℤ) ^ 2 * (((n - 1 : ℕ):ℤ))) := by
    exact_mod_cast h
  rw [Int.ofNat_sub hn1, Int.natCast_one] at hc
  -- Exact factorization over ℤ: x² − n·x − n²(n−1) = (x − n(q+1))·(x + qn),
  -- using n − 1 = q² + q.
  have hid : ∀ x : ℤ, x ^ 2 - (n:ℤ) * x - (n:ℤ) ^ 2 * ((n:ℤ) - 1)
      = (x - (n:ℤ) * ((q:ℤ) + 1)) * (x + (q:ℤ) * (n:ℤ)) := by
    intro x; rw [hn]; push_cast; ring
  by_contra hcon
  rw [not_le] at hcon  -- n*(q+1) < m
  have hm : (n:ℤ) * ((q:ℤ) + 1) < (m:ℤ) := Int.ofNat_lt.mpr hcon
  -- Both factors are positive, so the quadratic is > 0 — contradicting hc.
  have hpos : (0:ℤ) < (m:ℤ) ^ 2 - (n:ℤ) * (m:ℤ) - (n:ℤ) ^ 2 * ((n:ℤ) - 1) := by
    rw [hid]
    have hqn : (0:ℤ) ≤ (q:ℤ) * (n:ℤ) := by positivity
    exact mul_pos (sub_pos.mpr hm) (by linarith)
  -- hc says the quadratic is ≤ 0; contradiction.
  have hle' : (m:ℤ) ^ 2 - (n:ℤ) * (m:ℤ) - (n:ℤ) ^ 2 * ((n:ℤ) - 1) ≤ 0 := by linarith
  exact absurd hle' (not_le.mpr hpos)

/-- Counting helper: for a finset `F` of cells all in row `a`, the number of
ordered pairs of distinct-column cells is `r * (r - 1)` where `r = #F`. -/
lemma card_prod_filter_ne {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (F : Finset (α × β)) (hF : ∀ p ∈ F, p.1 = a) :
    #((F ×ˢ F).filter fun x => x.1.2 ≠ x.2.2) = #F * (#F - 1) := by
  -- The "equal column" part of F ×ˢ F is the diagonal (pairs of equal cells),
  -- because two cells of F with equal columns are equal (same row a).
  have heq : (F ×ˢ F).filter (fun x => x.1.2 = x.2.2)
      = (F ×ˢ F).filter fun x => x.1 = x.2 := by
    apply filter_congr
    intro x hx
    obtain ⟨h₁, h₂⟩ := mem_product.mp hx
    constructor
    · intro hc
      have e1 : x.1.1 = x.2.1 := (hF _ h₁).trans (hF _ h₂).symm
      exact Prod.ext e1 hc
    · intro hx'
      rw [Prod.ext_iff] at hx'
      exact hx'.2
  -- The diagonal is the image of F under the doubling map, so it has card #F.
  have hdiag : (F ×ˢ F).filter fun x => x.1 = x.2
      = F.image fun p => (p, p) := by
    ext ⟨p, q⟩
    constructor
    · intro h
      rw [mem_filter, mem_product] at h
      obtain ⟨⟨hp, _⟩, hx⟩ := h
      refine mem_image.mpr ⟨p, hp, ?_⟩
      exact Prod.ext rfl hx
    · intro h
      rw [mem_image] at h
      obtain ⟨y, hy, hyq⟩ := h
      have e1 : y = p := congrArg Prod.fst hyq
      have e2 : y = q := congrArg Prod.snd hyq
      subst e1; subst e2
      rw [mem_filter, mem_product]
      exact ⟨⟨hy, hy⟩, rfl⟩
  have hinj : Set.InjOn (fun p => (p, p)) (F : Set (α × β)) := by
    intro u _ v _ huv
    simpa using congrArg Prod.fst huv
  have hsplit : #((F ×ˢ F).filter fun x => x.1.2 ≠ x.2.2)
      = #(F ×ˢ F) - #((F ×ˢ F).filter fun x => x.1.2 = x.2.2) := by
    have h := card_filter_add_card_filter_not (fun x : (α × β) × (α × β) => x.1.2 ≠ x.2.2)
      (s := F ×ˢ F)
    have hn : (F ×ˢ F).filter (fun x => ¬(x.1.2 ≠ x.2.2))
        = (F ×ˢ F).filter fun x => x.1.2 = x.2.2 := by
      apply filter_congr
      intro x _
      simp
    rw [hn] at h
    omega
  calc #((F ×ˢ F).filter fun x => x.1.2 ≠ x.2.2)
      = #(F ×ˢ F) - #((F ×ˢ F).filter fun x => x.1.2 = x.2.2) := hsplit
    _ = #F * #F - #((F ×ˢ F).filter fun x => x.1.2 = x.2.2) := by rw [card_product]
    _ = #F * #F - #(F.image fun p => (p, p)) := by rw [heq, hdiag]
    _ = #F * #F - #F := by rw [card_image_of_injOn hinj]
    _ = #F * (#F - 1) := by
        cases k : #F with
        | zero => rfl
        | succ j =>
          have hred : j + 1 - 1 = j := rfl
          rw [hred]
          have e : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by ring
          rw [e]
          omega

/-- **KST bound**: a rectangle-free set in an `n × n` grid, where `n = q² + q + 1`,
has at most `n * (q + 1)` cells. -/
theorem kst_bound {q n : ℕ} (hn : n = q ^ 2 + q + 1) [NeZero n]
    (P : Finset (Fin n × Fin n))
    (hP : ∀ y₁ y₂ z₁ z₂, y₁ < y₂ → z₁ < z₂ →
      ¬((y₁, z₁) ∈ P ∧ (y₁, z₂) ∈ P ∧ (y₂, z₁) ∈ P ∧ (y₂, z₂) ∈ P)) :
    #P ≤ n * (q + 1) := by
  -- row sums r y = #{z | (y, z) ∈ P}
  set r : Fin n → ℕ := fun y => #(P.filter (fun p => p.1 = y)) with hr_def
  have hsum_r : ∑ y, r y = #P := by
    -- P is the disjoint union of its fibers over the first coordinate
    set t : Fin n → Finset (Fin n × Fin n) := fun y => P.filter fun q => q.1 = y with ht_def
    set S : Finset (Σ y : Fin n, Fin n × Fin n) := (Finset.univ : Finset (Fin n)).sigma t with hS_def
    have hbij : (S.image Sigma.snd) = P := by
      ext p
      constructor
      · intro hp
        obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp
        subst hqp
        exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).1
      · intro hp
        refine Finset.mem_image.mpr ⟨⟨p.1, p⟩, ?_, rfl⟩
        rw [hS_def, Finset.mem_sigma]
        exact ⟨Finset.mem_univ _, by
          rw [ht_def]; exact Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hinj : Set.InjOn Sigma.snd (S : Set (Σ y : Fin n, Fin n × Fin n)) := by
      intro a ha b hb hab
      obtain ⟨y₁, x⟩ := a
      obtain ⟨y₂, z⟩ := b
      subst hab  -- replaces z by x everywhere
      rw [hS_def, ht_def] at ha hb
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at ha hb
      have hy : y₁ = y₂ := ((ha.2).2).symm.trans (hb.2).2
      rw [hy]
    calc ∑ y, r y = ∑ y ∈ (Finset.univ : Finset (Fin n)), #((P.filter fun q => q.1 = y)) := rfl
      _ = #S := by
        rw [hS_def]; exact (Finset.card_sigma _ _).symm
      _ = #(S.image Sigma.snd) :=
        (Finset.card_image_of_injOn hinj).symm
      _ = #P := by rw [hbij]
  -- pair count: Σ_y r y * (r y - 1) ≤ n * (n - 1)
  have hpair : ∑ y, r y * (r y - 1) ≤ n * (n - 1) := by
    -- T: same-row ordered pairs of distinct-column cells, grouped by row.
    set F : Fin n → Finset (Fin n × Fin n) := fun y => P.filter fun p => p.1 = y with hF_def
    have hfiber : ∀ (y : Fin n) (p : Fin n × Fin n), p ∈ F y ↔ (p ∈ P ∧ p.1 = y) := by
      intro y p
      rw [hF_def]
      exact mem_filter
    set T : Finset (Σ y : Fin n, (Fin n × Fin n) × (Fin n × Fin n)) :=
      (Finset.univ : Finset (Fin n)).sigma fun y => ((F y ×ˢ F y).filter fun x => x.1.2 ≠ x.2.2) with hT_def
    -- #T = ∑ y, r y * (r y - 1), by the counting lemma.
    have hcard : ∀ y : Fin n, #((F y ×ˢ F y).filter fun x => x.1.2 ≠ x.2.2) = r y * (r y - 1) := by
      intro y
      refine card_prod_filter_ne y (F y) ?_
      intro p hp
      exact (hfiber y p).mp hp |>.2
    have hTsum : ∑ y, r y * (r y - 1) = #T := by
      rw [hT_def]
      show ∑ y ∈ (Finset.univ : Finset (Fin n)), r y * (r y - 1)
          = #(Finset.univ.sigma fun y => ((F y ×ˢ F y).filter fun x => x.1.2 ≠ x.2.2))
      rw [card_sigma]
      refine sum_congr rfl fun y _ => ?_
      exact (hcard y).symm
    -- Inject T into the ordered pairs of distinct columns.
    set U : Finset (Fin n × Fin n) :=
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun c => c.1 ≠ c.2 with hU_def
    have hcardU : #U = n * (n - 1) := by
      rw [hU_def]
      -- diagonal part: cells with equal coordinates
      have heq : ((univ : Finset (Fin n)) ×ˢ univ).filter fun c => c.1 = c.2
          = (univ : Finset (Fin n)).image fun y => (y, y) := by
        ext ⟨p, q⟩
        constructor
        · intro h
          rw [mem_filter, mem_product] at h
          obtain ⟨⟨hp₁, hp₂⟩, hc⟩ := h
          refine mem_image.mpr ⟨p, Finset.mem_univ _, ?_⟩
          exact Prod.ext rfl hc
        · intro h
          rw [mem_image] at h
          obtain ⟨y, hy, hyq⟩ := h
          have e1 : y = p := congrArg Prod.fst hyq
          have e2 : y = q := congrArg Prod.snd hyq
          subst e1; subst e2
          rw [mem_filter, mem_product]
          exact ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
      have hinjD : Set.InjOn (fun y => (y, y)) ((univ : Finset (Fin n)) : Set (Fin n)) := by
        intro u _ v _ huv
        simpa using congrArg Prod.fst huv
      have hdiagcard : #((univ : Finset (Fin n)).image fun y => (y, y)) = n := by
        rw [card_image_of_injOn hinjD]
        simp
      -- split into equal / unequal parts
      have hsplit : Finset.card (((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter fun c => c.1 ≠ c.2)
          = Finset.card ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)))
            - Finset.card (((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter fun c => c.1 = c.2) := by
        have h := card_filter_add_card_filter_not
          (fun c : Fin n × Fin n => c.1 ≠ c.2) (s := (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)))
        have hn : (((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter fun c => ¬(c.1 ≠ c.2))
            = (((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter fun c => c.1 = c.2) := by
          refine filter_congr fun _ _ => not_not
        rw [hn] at h
        omega
      rw [hsplit, heq, hdiagcard]
      simp only [card_product, card_univ, Fintype.card_fin]
      cases j : n with
      | zero => rfl
      | succ k =>
        have e1 : (k + 1) * ((k + 1) - 1) = (k + 1) * k := by
          rw [Nat.add_sub_cancel_right]
        have e2 : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    -- The map: same-row ordered pairs of cells go to their column pair.
    -- Defined on the whole Sigma type so that elements are plain dependent pairs.
    set g : (Σ y : Fin n, (Fin n × Fin n) × (Fin n × Fin n)) → Fin n × Fin n := fun a => (a.2.1.2, a.2.2.2) with hg_def
    have hmaps : Set.MapsTo g (T : Set (Σ y : Fin n, (Fin n × Fin n) × (Fin n × Fin n))) (U : Set _) := by
      intro a ha
      obtain ⟨y, u⟩ := a
      rw [hT_def, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at ha
      simp only [hg_def, hU_def, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact fun h => ha.2.2 h
    have hinjT : Set.InjOn g (T : Set (Σ y : Fin n, (Fin n × Fin n) × (Fin n × Fin n))) := by
      intro a ha b hb hab
      obtain ⟨y₁, u⟩ := a  -- u = (cell1, cell2), both cells of row y₁
      obtain ⟨y₂, v⟩ := b
      simp only [hT_def, mem_coe, mem_sigma, mem_filter] at ha hb
      have hu : u ∈ F y₁ ×ˢ F y₁ := (ha.2).1
      have hne : u.1.2 ≠ u.2.2 := (ha.2).2
      have hv : v ∈ F y₂ ×ˢ F y₂ := (hb.2).1
      obtain ⟨c₁, c₂⟩ := u  -- the two cells of row y₁
      obtain ⟨d₁, d₂⟩ := v  -- the two cells of row y₂
      rw [mem_product] at hu hv
      have hc1 : c₁ ∈ P ∧ c₁.1 = y₁ := (hfiber _ _).mp hu.1
      have hc2 : c₂ ∈ P ∧ c₂.1 = y₁ := (hfiber _ _).mp hu.2
      have hd1 : d₁ ∈ P ∧ d₁.1 = y₂ := (hfiber _ _).mp hv.1
      have hd2 : d₂ ∈ P ∧ d₂.1 = y₂ := (hfiber _ _).mp hv.2
      -- hab says the two column pairs agree: c-col₁ = d-col₁ and c-col₂ = d-col₂
      have hcols : (c₁.2, c₂.2) = (d₁.2, d₂.2) := by
        rw [hg_def] at hab
        simpa using hab
      obtain ⟨hcol1, hcol2⟩ := Prod.eq_iff_fst_eq_snd_eq.mp hcols
      -- normalize the projection notation away
      have hc1' : c₁.2 = d₁.2 := hcol1
      have hc2' : c₂.2 = d₂.2 := hcol2
      -- four rectangle corners lie in P, all written with c-columns
      have m11 : (y₁, c₁.2) ∈ P := by rw [← hc1.2]; exact hc1.1
      have m12 : (y₁, c₂.2) ∈ P := by rw [← hc2.2]; exact hc2.1
      have m21 : (y₂, c₁.2) ∈ P := by rw [hc1', ← hd1.2]; exact hd1.1
      have m22 : (y₂, c₂.2) ∈ P := by rw [hc2', ← hd2.2]; exact hd2.1
      by_cases hyr : y₁ < y₂
      · -- rows ordered: split on columns; the equal case contradicts hne
        rcases lt_trichotomy c₁.2 c₂.2 with hc | hc | hc
        · exact absurd ⟨m11, m12, m21, m22⟩ (hP y₁ y₂ c₁.2 c₂.2 hyr hc)
        · exfalso; rw [hc] at hne; exact hne rfl
        · exact absurd ⟨m12, m11, m22, m21⟩ (hP y₁ y₂ c₂.2 c₁.2 hyr hc)
      · by_cases hyr' : y₂ < y₁
        · -- other row order; d-columns equal c-columns via hab', then trichotomy
          rcases lt_trichotomy c₁.2 c₂.2 with hc | hc | hc
          · exact absurd ⟨m21, m22, m11, m12⟩ (hP y₂ y₁ c₁.2 c₂.2 hyr' hc)
          · exfalso; rw [hc] at hne; exact hne rfl
          · exact absurd ⟨m22, m21, m12, m11⟩ (hP y₂ y₁ c₂.2 c₁.2 hyr' hc)
        · -- rows equal: cells agree coordinatewise, so the pairs are equal
          have hyy : y₁ = y₂ := by omega
          subst hyy
          have ecd1 : c₁ = d₁ := Prod.ext (hc1.2.trans hd1.2.symm) hc1'
          have ecd2 : c₂ = d₂ := Prod.ext (hc2.2.trans hd2.2.symm) hc2'
          exact Sigma.ext rfl (by rw [ecd1, ecd2])
    calc ∑ y, r y * (r y - 1) = #T := hTsum
      _ ≤ #U := card_le_card_of_injOn g hmaps hinjT
      _ = n * (n - 1) := hcardU
  -- Cauchy–Schwarz: (#P)² = (∑ r)² ≤ n * ∑ r²
  have hcs : (∑ y, r y) ^ 2 ≤ n * ∑ y, r y ^ 2 := by
    simpa using cauchy_schwarz_nat Finset.univ r
  -- pointwise: k * (k - 1) + k = k ^ 2
  have hpoint : ∀ k : ℕ, k * (k - 1) + k = k ^ 2 := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel]
      ring
  -- combine: Σ r² = Σ r(r-1) + #P ≤ n(n-1) + #P
  have hsumsq : (∑ y, r y ^ 2 : ℕ) ≤ #P + n * (n - 1) := by
    have h1 : ∑ y, r y ^ 2 = ∑ y, r y * (r y - 1) + ∑ y, r y := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun y _ => (hpoint (r y)).symm
    rw [h1, ← hsum_r]
    omega
  -- chain: m² ≤ n * Σ r² ≤ n * (#P + n(n-1)) = n*#P + n²(n-1)
  have hchain : #P ^ 2 ≤ n * #P + n ^ 2 * (n - 1) := by
    calc #P ^ 2 = (∑ y, r y) ^ 2 := by rw [← hsum_r]
      _ ≤ n * ∑ y, r y ^ 2 := hcs
      _ ≤ n * (#P + n * (n - 1)) := Nat.mul_le_mul_left n hsumsq
      _ = n * #P + n ^ 2 * (n - 1) := by ring
  exact kst_quadratic (Nat.pos_of_neZero n) hn hchain

end PlaneBox