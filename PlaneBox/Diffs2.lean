import Mathlib
import PlaneBox.Rep
import PlaneBox.SingerB
import PlaneBox.Stable

/-! Helpers for part (c): distinct differences in the Singer set, second batch. -/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

/-- 1. Two powers with exponents below n that differ by a factor from F are equal. -/
theorem eq_of_scalar (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (k l : ZMod n) (r : F) (h : ((g ^ k.val : Kˣ) : K) = algebraMap F K r * ((g ^ l.val : Kˣ) : K)) :
    k = l := by
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at h
    exact (Units.ne_zero _) h
  have hbij := (rep_bijective hn hq h3 g hg).1
  let p1 : ZMod n × Fˣ := (k, 1)
  let p2 : ZMod n × Fˣ := (l, Units.mk0 r hr)
  have himage : ((g ^ k.val : Kˣ) * Units.map (algebraMap F K).toMonoidHom 1)
      = ((g ^ l.val : Kˣ) * Units.map (algebraMap F K).toMonoidHom (Units.mk0 r hr)) := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.coe_map]
    calc (((g ^ k.val : Kˣ) : K)) * algebraMap F K 1
        = ((g ^ k.val : Kˣ) : K) := by rw [map_one, mul_one]
      _ = algebraMap F K r * ((g ^ l.val : Kˣ) : K) := h
      _ = (((g ^ l.val : Kˣ)) : K) * algebraMap F K (Units.mk0 r hr) := by
          rw [mul_comm]; congr
  have key : p1 = p2 := hbij himage
  exact congrArg Prod.fst key

/-- Trichotomy helper (from the green probe): naturals below `2 * n` that are congruent mod `n`
are equal or differ by exactly `n`. -/
theorem nat_modEq_lt_two_mul_trichotomy {n : ℕ} [NeZero n] {x y : ℕ}
    (hx : x < 2 * n) (hy : y < 2 * n) (hxy : x ≡ y [MOD n]) :
    x = y ∨ y + n = x ∨ x + n = y := by
  rcases le_total x y with hle | hle
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hxy
    have hb : k ≤ 1 := by
      by_contra hcon; replace hcon : 2 ≤ k := by omega
      have := Nat.mul_le_mul_left n hcon
      rw [← hk] at this
      have hsub : y - x ≤ y := Nat.sub_le y x
      omega
    interval_cases k
    · left; rw [mul_zero] at hk; omega
    · right; right; rw [mul_one] at hk; omega
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hxy.symm
    have hb : k ≤ 1 := by
      by_contra hcon; replace hcon : 2 ≤ k := by omega
      have := Nat.mul_le_mul_left n hcon
      rw [← hk] at this
      have hsub : x - y ≤ x := Nat.sub_le x y
      omega
    interval_cases k
    · left; rw [mul_zero] at hk; omega
    · right; left; rw [mul_one] at hk; omega

/-- Helper for lemma 2: if `a + d = c + b` in `ZMod n`, then the two products differ by a
nonzero scalar from `F`. -/
theorem pow_prod_eq_scalar_of_sum_eq (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    {a b c d : ZMod n} (hs : a + d = c + b) :
    ∃ s : F, s ≠ 0 ∧ ((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K)
      = algebraMap F K s * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
  have hcast : ((a.val + d.val : ℕ) : ZMod n) = ((c.val + b.val : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_add]
    simp only [ZMod.natCast_zmod_val]
    exact hs
  have hxy : a.val + d.val ≡ c.val + b.val [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast
  have hx : a.val + d.val < 2 * n := by
    have ha := ZMod.val_lt a; have hd := ZMod.val_lt d; omega
  have hy : c.val + b.val < 2 * n := by
    have hc := ZMod.val_lt c; have hb := ZMod.val_lt b; omega
  rcases nat_modEq_lt_two_mul_trichotomy hx hy hxy with heq | hgt | hlt
  · -- exponents equal: the products are literally equal.
    refine ⟨1, one_ne_zero, ?_⟩
    calc ((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K)
        = ((g ^ (a.val + d.val) : Kˣ) : K) := by rw [pow_add, Units.val_mul]
      _ = ((g ^ (c.val + b.val) : Kˣ) : K) := by rw [heq]
      _ = ((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K) := by rw [pow_add, Units.val_mul]
      _ = algebraMap F K 1 * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
          rw [map_one, one_mul]
  · -- a.val + d.val = (c.val + b.val) + n: LHS gains the factor g^n = amap c0.
    obtain ⟨c0, hc0, hc⟩ := gn_is_scalar hn hq h3 g hg
    refine ⟨c0, hc0, ?_⟩
    calc ((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K)
        = ((g ^ (a.val + d.val) : Kˣ) : K) := by rw [pow_add, Units.val_mul]
      _ = ((g ^ (c.val + b.val + n) : Kˣ) : K) := by rw [hgt]
      _ = ((g ^ (c.val + b.val) : Kˣ) : K) * ((g ^ n : Kˣ) : K) := by
          rw [pow_add, Units.val_mul]
      _ = algebraMap F K c0 * (((g ^ (c.val + b.val) : Kˣ) : K)) := by rw [← hc]; ring
      _ = algebraMap F K c0 * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
          rw [pow_add, Units.val_mul]
  · -- (a.val + d.val) + n = c.val + b.val: RHS gains the factor g^n; use its inverse.
    obtain ⟨c0, hc0, hcn⟩ := gn_is_scalar hn hq h3 g hg
    have hcK : ((g ^ n : Kˣ) : K) * algebraMap F K c0⁻¹ = 1 := by
      rw [← hcn, ← map_mul, mul_inv_cancel₀ hc0, map_one]
    refine ⟨c0⁻¹, inv_ne_zero hc0, ?_⟩
    have hstep : algebraMap F K c0⁻¹
        * (((g ^ (a.val + d.val) : Kˣ) : K) * ((g ^ n : Kˣ) : K))
        = (((g ^ (a.val + d.val) : Kˣ) : K)) := by
      calc algebraMap F K c0⁻¹
            * (((g ^ (a.val + d.val) : Kˣ) : K) * ((g ^ n : Kˣ) : K))
          = (((g ^ (a.val + d.val) : Kˣ) : K))
            * (((g ^ n : Kˣ) : K) * algebraMap F K c0⁻¹) := by ring
        _ = (((g ^ (a.val + d.val) : Kˣ) : K)) * 1 := by rw [hcK]
        _ = (((g ^ (a.val + d.val) : Kˣ) : K)) := mul_one _
    calc ((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K)
        = (((g ^ (a.val + d.val) : Kˣ) : K)) := by rw [pow_add, Units.val_mul]
      _ = algebraMap F K c0⁻¹ * (((g ^ (a.val + d.val) : Kˣ) : K) * ((g ^ n : Kˣ) : K)) := hstep.symm
      _ = algebraMap F K c0⁻¹ * ((g ^ (a.val + d.val + n) : Kˣ) : K) := by
          simp only [← Units.val_mul, ← pow_add]
      _ = algebraMap F K c0⁻¹ * ((g ^ (c.val + b.val) : Kˣ) : K) := by rw [hlt]
      _ = algebraMap F K c0⁻¹ * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
          simp only [pow_add, Units.val_mul]

/-- 2. Equal differences of exponents: the products differ by a factor from F. -/
theorem scalar_of_diff (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (a b c d : ZMod n) (h : a - b = c - d) :
    ∃ r : F, r ≠ 0 ∧ ((g ^ a.val : Kˣ) : K) * ((g ^ d.val : Kˣ) : K)
      = algebraMap F K r * (((g ^ c.val : Kˣ) : K) * ((g ^ b.val : Kˣ) : K)) := by
  have hs : a + d = c + b := by linear_combination h
  exact pow_prod_eq_scalar_of_sum_eq hn hq h3 g hg hs

/-- 3. Only linear algebra: if h moves two members u, w of a plane W into W, and h is not in F,
then w is a multiple of u. -/
theorem multiple_of_moved (h3 : Module.finrank F K = 3) (W : Submodule F K)
    (hW : Module.finrank F W = 2) (h u w : K) (hh : h ∉ Set.range (algebraMap F K)) (hu0 : u ≠ 0)
    (hu : u ∈ W) (hw : w ∈ W) (hhu : h * u ∈ W) (hhw : h * w ∈ W) :
    ∃ r : F, w = algebraMap F K r * u := by
  classical
  by_contra hnw
  push_neg at hnw
  -- If w is not a multiple of u, then u and w are independent over F.
  have hli : LinearIndependent F (![u, w] : Fin 2 → K) := by
    rw [LinearIndependent.pair_iff' hu0]
    intro c hc
    apply hnw c
    rw [← Algebra.smul_def]
    exact hc.symm
  -- Their span has dimension 2 (hence equals W), and every element of W is a • u + b • w.
  -- Bridge: the range of ![u, w] is the two-element set {u, w}.
  have hrw : Set.range (![u, w] : Fin 2 → K) = ({u, w} : Set K) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  have hle : Submodule.span F (Set.range (![u, w] : Fin 2 → K)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [hu, hw]
  have hrank : Module.finrank F (Submodule.span F (Set.range (![u, w] : Fin 2 → K))) = 2 := by
    rw [finrank_span_eq_card hli]
    decide
  have hspan : Submodule.span F (Set.range (![u, w] : Fin 2 → K)) = W :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hrank, hW])
  -- So every element of W is a • u + b • w; multiplying by h stays in W.
  have hstab : ∀ x ∈ W, h * x ∈ W := by
    intro x hx
    rw [← hspan, hrw] at hx
    rw [Submodule.mem_span_pair] at hx
    obtain ⟨a, b, hab⟩ := hx
    have h1 : h * (a • u + b • w) = a • (h * u) + b • (h * w) := by
      rw [mul_add]
      simp only [Algebra.smul_def]
      ring
    rw [← hab, h1]
    exact Submodule.add_mem W (Submodule.smul_mem W a hhu) (Submodule.smul_mem W b hhw)
  -- But then h is in F by the stable-submodule lemma: contradiction.
  exact hh (mem_range_of_stable h3 W hW h hstab)

end PlaneBox
