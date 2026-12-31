import PlaneBox.Defs2
import PlaneBox.SingerA
import PlaneBox.SingerD
import PlaneBox.Count
import PlaneBox.Ker
import PlaneBox.Stable
import PlaneBox.Diffs
import PlaneBox.Diffs2

namespace PlaneBox

theorem mem_singerSet {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (m : ℕ) :
    ((m : ZMod n) ∈ singerSet F g n ↔ Algebra.trace F K ((g ^ m : Kˣ) : K) = 0) := by
  have hq1 : 1 < q := one_lt_q hq
  simp only [singerSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [ZMod.val_natCast]
  -- `u = g^n` lies in the image of F: its `(q-1)`-st power is 1, so `u^q = u`
  have hupow : ((g ^ n : Kˣ) : K) ^ q = ((g ^ n : Kˣ) : K) := by
    calc ((g ^ n : Kˣ) : K) ^ q
        = ((g ^ n : Kˣ) : K) ^ ((q - 1) + 1) := by rw [Nat.sub_add_cancel hq1.le]
      _ = ((g ^ n : Kˣ) : K) * ((g ^ n : Kˣ) : K) ^ (q - 1) := pow_succ' _ _
      _ = ((g ^ n : Kˣ) : K) := by rw [gn_pow_qm1_one hn hq h3 g hg, mul_one]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_pow_card hq hupow
  have hc0 : c ≠ 0 := by
    intro hcon
    have h1 : ((g ^ n : Kˣ) : K) = 0 := by rw [← hc, hcon, map_zero]
    exact (g ^ n).ne_zero h1
  -- `g^m = c^(m/n) • g^(m % n)` in K, with a nonzero scalar from F
  have hsplit : ((g ^ m : Kˣ) : K) = algebraMap F K (c ^ (m / n)) * ((g ^ (m % n) : Kˣ) : K) := by
    have hu : g ^ m = (g ^ n) ^ (m / n) * g ^ (m % n) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      exact (Nat.div_add_mod m n).symm
    have hval : (((g ^ m : Kˣ) : K)) = ((g ^ n : Kˣ) : K) ^ (m / n) * ((g ^ (m % n) : Kˣ) : K) := by
      rw [hu, Units.val_mul, Units.val_pow_eq_pow_val]
    calc ((g ^ m : Kˣ) : K)
        = ((g ^ n : Kˣ) : K) ^ (m / n) * ((g ^ (m % n) : Kˣ) : K) := hval
      _ = algebraMap F K c ^ (m / n) * ((g ^ (m % n) : Kˣ) : K) := by rw [← hc]
      _ = algebraMap F K (c ^ (m / n)) * ((g ^ (m % n) : Kˣ) : K) := by rw [map_pow]
  -- a nonzero scalar from F does not change whether the trace is zero
  have htr : Algebra.trace F K (((g ^ m : Kˣ) : K)) =
      c ^ (m / n) * Algebra.trace F K ((g ^ (m % n) : Kˣ) : K) := by
    rw [hsplit, ← Algebra.smul_def]
    have h2 : Algebra.trace F K (c ^ (m / n) • ((g ^ (m % n) : Kˣ) : K)) =
        c ^ (m / n) • Algebra.trace F K ((g ^ (m % n) : Kˣ) : K) :=
      LinearMap.map_smul_of_tower _ _ _
    rw [h2, smul_eq_mul]
  rw [htr]
  constructor
  · intro h; rw [h]; exact mul_zero _
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 (pow_ne_zero _ hc0)
    · exact h2

theorem card_singerSet {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    (singerSet F g n).card = q + 1 := by
  classical
  have hq1 : 1 < q := one_lt_q hq
  -- the two counts of the trace-zero units
  obtain hA := card_trace_zero_units hn hq h3 g hg
  obtain hB := card_trace_zero_units_add_one hq h3
  -- so s * (q - 1) + 1 = q^2, hence s * (q - 1) = q^2 - 1
  have heq : (singerSet F g n).card * (q - 1) + 1 = q ^ 2 := by rw [← hA, hB]
  -- write q = m + 1 with m > 0; then everything is polynomial in m
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 0 < m := by omega
  have heq' : (singerSet F g n).card * m + 1 = (m + 1) ^ 2 := by simpa using heq
  -- so s * m = (m + 2) * m, and cancel the positive factor m
  have hgoal : (singerSet F g n).card * m = (m + 2) * m := by nlinarith
  exact Nat.eq_of_mul_eq_mul_right hm hgoal

theorem distinctDiffs_singerSet {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    DistinctDiffs (singerSet F g n) := by
  intro a ha b hb c hc d hd hab
  -- membership in the Singer set means trace zero
  have ha' : ((a.val : ℕ) : ZMod n) ∈ singerSet F g n := by rwa [ZMod.natCast_zmod_val]
  have ma : Algebra.trace F K ((g ^ a.val : Kˣ) : K) = 0 := (mem_singerSet hn hq h3 g hg a.val).mp ha'
  have hb' : ((b.val : ℕ) : ZMod n) ∈ singerSet F g n := by rwa [ZMod.natCast_zmod_val]
  have mb : Algebra.trace F K ((g ^ b.val : Kˣ) : K) = 0 := (mem_singerSet hn hq h3 g hg b.val).mp hb'
  have hc' : ((c.val : ℕ) : ZMod n) ∈ singerSet F g n := by rwa [ZMod.natCast_zmod_val]
  have mc : Algebra.trace F K ((g ^ c.val : Kˣ) : K) = 0 := (mem_singerSet hn hq h3 g hg c.val).mp hc'
  have hd' : ((d.val : ℕ) : ZMod n) ∈ singerSet F g n := by rwa [ZMod.natCast_zmod_val]
  have md : Algebra.trace F K ((g ^ d.val : Kˣ) : K) = 0 := (mem_singerSet hn hq h3 g hg d.val).mp hd'
  by_cases hne : a = b
  · exact Or.inl hne
  · right
    -- W is the kernel of the trace, a plane in K
    let W : Submodule F K := LinearMap.ker (Algebra.trace F K)
    have hW : Module.finrank F W = 2 := finrank_ker_trace h3
    -- u = g^b is nonzero
    have hub0 : ((g ^ b.val : Kˣ) : K) ≠ 0 := Units.ne_zero _
    -- h = g^a / g^b is not in F, by lemma 1
    have hhF : ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ ∉ Set.range (algebraMap F K) := by
      intro hex
      obtain ⟨r, hr⟩ := hex
      apply hne
      refine eq_of_scalar hn hq h3 g hg a b r ?_
      calc ((g ^ a.val : Kˣ) : K)
          = ((g ^ a.val : Kˣ) : K) * (((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ b.val : Kˣ) : K)) := by
            rw [inv_mul_cancel₀ hub0, mul_one]
        _ = algebraMap F K r * ((g ^ b.val : Kˣ) : K) := by rw [hr, ← mul_assoc]
    -- u = g^b and w = g^d lie in W, and are nonzero
    have huW : ((g ^ b.val : Kˣ) : K) ∈ W := by
      simp only [W, LinearMap.mem_ker, LinearMap.coe_mk] at *; exact mb
    have hwW : ((g ^ d.val : Kˣ) : K) ∈ W := by
      simp only [W, LinearMap.mem_ker] at *; exact md
    -- h moves u and w into W
    have hhhu : ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ b.val : Kˣ) : K) ∈ W := by
      have : ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ b.val : Kˣ) : K)
          = (g ^ a.val : Kˣ) := by
        rw [mul_assoc, inv_mul_cancel₀ hub0, mul_one]
      rw [this]; exact ma
    obtain ⟨s, hs0, hprod⟩ := scalar_of_diff hn hq h3 g hg a b c d hab
    -- lemma 2 + cancellation: h * w = s * g^c (as algebraMap), so it lies in W (trace zero)
    have hhhw : ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ d.val : Kˣ) : K) ∈ W := by
      -- multiply both sides by g^b (mul_right_cancel₀), use hprod, cancel g^b⁻¹ * g^b
      have hgoal : ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ d.val : Kˣ) : K)
          = algebraMap F K s * ((g ^ c.val : Kˣ) : K) := by
        apply mul_right_cancel₀ hub0
        calc ((g ^ a.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ d.val : Kˣ) : K)
              * ((g ^ b.val : Kˣ) : K)
            = (((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K))
              * (((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ b.val : Kˣ) : K)) := by ring
          _ = (algebraMap F K s * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)))
              * (((g ^ b.val : Kˣ) : K)⁻¹ * ((g ^ b.val : Kˣ) : K)) := by rw [hprod]
          _ = algebraMap F K s * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
            rw [inv_mul_cancel₀ hub0, mul_one]
          _ = (algebraMap F K s * ((g ^ c.val : Kˣ) : K)) * ((g ^ b.val : Kˣ) : K) := by ring
      simp only [W, LinearMap.mem_ker]
      rw [hgoal, trace_algebraMap_mul, mc, smul_zero]
    -- lemma 3: w is a multiple of u; lemma 1 then gives d = b and a = c
    obtain ⟨t, ht⟩ := multiple_of_moved h3 W hW _ _ _ hhF hub0 huW hwW hhhu hhhw
    have hdb : d = b := eq_of_scalar hn hq h3 g hg d b t ht
    have hac : a = c := by
      rw [hdb] at hab
      -- hab : a - b = c - b; add b to both sides and cancel via abel
      have h1 := congrArg (· + b) hab
      have h2 : ∀ x y : ZMod n, (x - y) + y = x := fun _ _ => by abel
      rw [h2, h2] at h1
      exact h1
    exact ⟨hac, hdb.symm⟩

theorem exists_fields {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : Field K) (_ : Fintype K) (_ : Algebra F K)
      (g : Kˣ), Fintype.card F = q ∧ Module.finrank F K = 3 ∧ ∀ x : Kˣ, x ∈ Subgroup.zpowers g :=
  exists_fields_singer hq

end PlaneBox
