import Mathlib
import PlaneBox.SingerB

/-!
# The representation bijection `ZMod n × Fˣ ≃ Kˣ` (Stage 2 helper)

Every nonzero element of `K` is `g^m` with a natural number `m < q³ - 1`. Splitting
`m = n * (m/n) + m % n` and using that `g^n` is a scalar from `F` (`gn_is_scalar`) gives
`g^m = g^(m % n) * c'`, with `c'` the image of a unit of `F`. Since both sides have
`q³ - 1 = n * (q - 1)` elements, surjectivity plus a cardinality check proves bijectivity
(`Fintype.bijective_iff_surjective_and_card`).
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

theorem rep_bijective (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    Function.Bijective (fun p : ZMod n × Fˣ =>
      g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2) := by
  classical -- gives DecidableEq for the finite fields, hence Fintype instances on units
  -- `q ≥ 2`, hence `0 < q³ - 1`
  have hq1 : 1 < q := one_lt_q hq
  have hpos : 0 < q ^ 3 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  -- both sides have `q³ - 1` elements, since `n * (q - 1) = q³ - 1`
  have hcard : Fintype.card (ZMod n × Fˣ) = Fintype.card Kˣ := by
    rw [Fintype.card_prod, ZMod.card]
    have hFKu : Fintype.card Fˣ = q - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hq]
    have hKKu : Fintype.card Kˣ = q ^ 3 - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, card_K hq h3]
    rw [hFKu, hKKu, hn]
    zify [Nat.cast_sub (show 1 ≤ q from by omega),
      Nat.cast_sub (show 1 ≤ q ^ 3 from Nat.one_le_pow _ _ (by omega))]
    ring_nf
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, hcard⟩
  · intro x
    -- Kˣ is finite, so `hg x` gives a NATURAL exponent: `g ^ m = x`
    have hpowmem : x ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.mpr (hg x)
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hpowmem
    -- split `m = n * (m / n) + m % n`; the first part is a scalar from `F`
    obtain ⟨c, hc0, hc⟩ := gn_is_scalar hn hq h3 g hg  -- `hc : algebraMap F K c = ((g^n : Kˣ) : K)`
    have hpow : ∀ t : ℕ, g ^ t = g ^ (t % n) * Units.map (algebraMap F K).toMonoidHom
        (Units.mk0 (c ^ (t / n)) (pow_ne_zero _ hc0)) := by
      intro t
      have heq : g ^ t = (g ^ n) ^ (t / n) * g ^ (t % n) := by
        rw [← pow_mul, ← pow_add]; congr 1; exact (Nat.div_add_mod t n).symm
      apply Units.ext
      have hval : ((Units.map (algebraMap F K).toMonoidHom
          (Units.mk0 (c ^ (t / n)) (pow_ne_zero _ hc0)) : Kˣ) : K)
          = algebraMap F K (c ^ (t / n)) := rfl
      have h2 : (((g ^ n) ^ (t / n) * g ^ (t % n) : Kˣ) : K)
          = ((g ^ n : Kˣ) : K) ^ (t / n) * ((g ^ (t % n) : Kˣ) : K) := by
        simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      have h3' : (((g ^ (t % n) : Kˣ) *
          (Units.map (algebraMap F K).toMonoidHom (Units.mk0 (c ^ (t / n)) (pow_ne_zero _ hc0)))
          : Kˣ) : K)
          = ((g ^ (t % n) : Kˣ) : K) * algebraMap F K (c ^ (t / n)) := by
        rw [Units.val_mul, hval]
      calc (((g ^ t : Kˣ) : K))
          = (((g ^ n) ^ (t / n) * g ^ (t % n) : Kˣ) : K) := by rw [heq]
        _ = ((g ^ n : Kˣ) : K) ^ (t / n) * ((g ^ (t % n) : Kˣ) : K) := h2
        _ = algebraMap F K (c ^ (t / n)) * ((g ^ (t % n) : Kˣ) : K) := by rw [← hc, ← map_pow]
        _ = (((g ^ (t % n) : Kˣ) :
              K) * algebraMap F K (c ^ (t / n))) := mul_comm _ _
        _ = (((g ^ (t % n) : Kˣ) *
              (Units.map (algebraMap F K).toMonoidHom
                (Units.mk0 (c ^ (t / n)) (pow_ne_zero _ hc0))) : Kˣ) : K) := h3'.symm
    refine ⟨⟨(↑m : ZMod n), Units.mk0 (c ^ (m / n)) (pow_ne_zero _ hc0)⟩, ?_⟩
    have hgoal : g ^ ((↑m : ZMod n).val) * ↑(Units.map (algebraMap F K).toMonoidHom
        (Units.mk0 (c ^ (m / n)) (pow_ne_zero _ hc0))) = x := by
      rw [ZMod.val_natCast n m, ← hpow m]
      exact hm
    exact hgoal

end PlaneBox