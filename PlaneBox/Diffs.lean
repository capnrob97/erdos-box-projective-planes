import Mathlib
import PlaneBox.Rep
import PlaneBox.SingerB
import PlaneBox.Stable

/-! Helpers for part (c): distinct differences in the Singer set. -/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

/-- The trace of `K` is linear over the image of `algebraMap F K`. -/
theorem trace_algebraMap_mul (c : F) (x : K) :
    Algebra.trace F K (algebraMap F K c * x) = c • Algebra.trace F K x := by
  rw [← Algebra.smul_def]
  exact LinearMap.map_smul _ _ _

/-- The trace-zero condition is invariant under adding a multiple of `n` to the exponent:
`g^n` is a scalar from `F`, and multiplying by a nonzero scalar does not change the trace. -/
theorem trace_g_zpow_add_mul {g : Kˣ} (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    {t m : ℕ} (ht : Algebra.trace F K ((g ^ t : Kˣ) : K) = 0) (m : ℕ) :
    Algebra.trace F K ((g ^ (t + n * m) : Kˣ) : K) = 0 := by
  obtain ⟨c, hc0, hc⟩ := gn_is_scalar hn hq h3 g hg
  have hpow : ∀ j : ℕ, ((g ^ (n * j) : Kˣ) : K) = algebraMap F K (c ^ j) := by
    intro j
    calc ((g ^ (n * j) : Kˣ) : K)
        = ((g ^ n : Kˣ) : K) ^ j := by rw [pow_mul, Units.val_pow_eq_pow_val]
      _ = (algebraMap F K c) ^ j := by rw [hc]
      _ = algebraMap F K (c ^ j) := (map_pow _ _ _).symm
  have hval : ((g ^ (t + n * m) : Kˣ) : K) = algebraMap F K (c ^ m) * ((g ^ t : Kˣ) : K) := by
    calc ((g ^ (t + n * m) : Kˣ) : K)
        = ((g ^ t : Kˣ) : K) * ((g ^ (n * m) : Kˣ) : K) := by
          rw [pow_add, Units.val_mul]
      _ = ((g ^ t : Kˣ) : K) * algebraMap F K (c ^ m) := by rw [hpow m]
      _ = algebraMap F K (c ^ m) * ((g ^ t : Kˣ) : K) := mul_comm _ _
  rw [hval]
  exact (trace_mul_algebraMap_eq_zero (pow_ne_zero _ hc0) _).mpr ht

end PlaneBox
