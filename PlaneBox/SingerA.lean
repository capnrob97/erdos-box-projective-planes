import Mathlib

open Polynomial

/-!
# Helper lemmas for `mem_singerSet` (Stage 2, part a)

Key facts: `orderOf g = q^3 - 1` from the hypothesis that every unit lies in `zpowers g`;
therefore `(g^n)^(q-1) = 1`, so `g^n ∈ algebraMap F K` (the roots of `x^(q-1) = 1` are exactly
the image of `algebraMap`, since the nonzero elements of F form a group of order q-1 and injects
into Kˣ). Then trace(g^m) is a scalar multiple of trace(g^(m % n)).
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

theorem one_lt_q (hq : Fintype.card F = q) : 1 < q := by
  rw [← hq]
  exact Fintype.one_lt_card

/-- `K` has cardinality `q^3`. -/
theorem card_K (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) :
    Fintype.card K = q ^ 3 := by
  have h1 : Fintype.card K = Fintype.card F ^ Module.finrank F K :=
    Module.card_eq_pow_finrank (K := F) (V := K)
  rw [hq, h3] at h1
  exact h1

/-- The order of a generator `g` of the units is `q^3 - 1`. -/
theorem orderOf_g (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) : orderOf g = q ^ 3 - 1 := by
  have hcard : Nat.card Kˣ = q ^ 3 - 1 := by
    classical
    rw [Nat.card_units, Nat.card_eq_fintype_card, card_K hq h3]
  have hord : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [hcard] at hord
  exact hord

/-- `n ∣ q^3 - 1`. -/
theorem n_dvd_q3 (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) : n ∣ q ^ 3 - 1 := by
  have hq1 : 1 < q := one_lt_q hq
  subst hn
  cases q with
  | zero => simp at hq1
  | succ r =>
    refine ⟨r, ?_⟩
    have h1 : ((r + 1) ^ 2 + (r + 1) + 1) * r + 1 = (r + 1) ^ 3 := by ring
    omega

/-- `(g^n)` raised to the power `q - 1` is `1`. -/
theorem gn_pow_qm1_one (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    ((g ^ n : Kˣ) : K) ^ (q - 1) = 1 := by
  have hord : orderOf g = q ^ 3 - 1 := orderOf_g hg hq h3
  -- n * (q - 1) = q^3 - 1 holds for every natural number q
  have hmul : n * (q - 1) = q ^ 3 - 1 := by
    subst hn
    cases q with
    | zero => simp
    | succ r =>
      have h1 : ((r + 1) ^ 2 + (r + 1) + 1) * r + 1 = (r + 1) ^ 3 := by ring
      rw [Nat.add_sub_cancel]
      omega
  calc ((g ^ n : Kˣ) : K) ^ (q - 1)
      = ((g : K)) ^ (n * (q - 1)) := by rw [Units.val_pow_eq_pow_val, ← pow_mul]
    _ = ((g : K)) ^ (orderOf g) := by rw [hmul, ← hord]
    _ = 1 := by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

/-- An element `z` of `K` with `z^q = z` (where `q = Fintype.card F`) lies in the image
of `algebraMap F K`: the polynomial `X^q - X` has at most `q` roots, and the injective
image of `F` already supplies `q` distinct roots. -/
theorem exists_eq_algebraMap_of_pow_card (hq : Fintype.card F = q) {z : K} (hz : z ^ q = z) :
    ∃ c : F, algebraMap F K c = z := by
  have hq1 : 1 < q := one_lt_q hq
  -- every point of the image is a root of `X^q - X` over K
  have hroot : ∀ c : F, IsRoot ((X ^ q - X : K[X])) (algebraMap F K c) := by
    intro c
    have hw : c ^ q = c := by rw [← hq]; exact FiniteField.pow_card c
    rw [IsRoot.def, eval_sub, eval_pow, eval_X]
    have hpow : (algebraMap F K c) ^ q = algebraMap F K (c ^ q) := (map_pow _ _ _).symm
    rw [hpow, hw, sub_self]
  -- the polynomial `X^q - X` has degree `q`, hence is nonzero with at most `q` roots
  have hdeg : (X ^ q - X : K[X]).natDegree = q := by
    have hlt : Polynomial.natDegree (X : K[X]) < Polynomial.natDegree ((X : K[X]) ^ q) := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact hq1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_X_pow]
  -- counting: the image supplies `q` distinct roots and there are at most `natDegree = q`,
  -- so the two sets of roots coincide; in particular every root lies in the image
  classical
  have hp_ne_zero : (X ^ q - X : K[X]) ≠ 0 := by
    intro hcon; rw [hcon] at hdeg; simp at hdeg; omega
  -- every point of the image is a root, hence lies in `roots.toFinset`
  have himage : Finset.image (algebraMap F K) Finset.univ ⊆
      (X ^ q - X : K[X]).roots.toFinset := by
    intro w hw
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne_zero]
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hw
    subst hc
    exact hroot c
  have hcard_img : (Finset.image (algebraMap F K) Finset.univ).card = q := by
    rw [Finset.card_image_of_injective _ (RingHom.injective (algebraMap F K)),
      Finset.card_univ, hq]
  -- the roots have at most `q` elements
  have hle1 : ((X ^ q - X : K[X]).roots.toFinset).card ≤ q := by
    calc ((X ^ q - X : K[X]).roots.toFinset).card
        ≤ Multiset.card ((X ^ q - X : K[X]).roots) := Multiset.toFinset_card_le _
      _ ≤ (X ^ q - X : K[X]).natDegree := Polynomial.card_roots' _
      _ = q := hdeg
  -- both sets have `q` elements, so they are equal
  have heq : Finset.image (algebraMap F K) Finset.univ = (X ^ q - X : K[X]).roots.toFinset :=
    Finset.eq_of_subset_of_card_le himage (by rw [hcard_img]; exact hle1)
  -- `z` is a root of `X^q - X`, hence lies in the image, so it comes from some `c : F`
  have hzroot : z ∈ (X ^ q - X : K[X]).roots := by
    rw [Polynomial.mem_roots hp_ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.mpr hz
  have hzim : z ∈ Finset.image (algebraMap F K) Finset.univ := by
    rw [heq]
    exact Multiset.mem_toFinset.mpr hzroot
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hzim
  exact ⟨c, hc⟩
