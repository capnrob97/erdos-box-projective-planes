import Mathlib
import PlaneBox.SingerA

/-!
# Helper lemmas for `card_singerSet` (Stage 2, part b)

Two facts used in the counting argument. Let `M := {m ∈ {0, …, q³−1} | trace(g^m) = 0}`.
Since `g` has order `q³ − 1`, every unit of `K` is `g^m` for exactly one `m < q³ − 1`; the
trace-zero elements form an F-space of dimension 2 (the trace is linear and nonzero), so
`M.card = q² − 1`.

On the other hand, `g^n` is a nonzero scalar in `F` (`gn_is_scalar`, via `(g^n)^(q−1) = 1`,
so `(g^n)^q = g^n`, hence it lies in the image of `algebraMap F K`). Then multiplying by it
does not change whether a trace is zero (`trace_mul_algebraMap_eq_zero`), so membership of
`m` in `M` depends only on `m % n`. Each residue class mod `n` inside `range (q³−1)` has
exactly `(q³−1)/n = q − 1` members, giving `(singerSet.card) · (q−1) = q²−1`, i.e. `card = q+1`.

The final counting was not completed before the deadline; see CLYDE_PROGRESS.md.
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

/-- `g^n` is a nonzero scalar coming from `F`. -/
theorem gn_is_scalar (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    ∃ c : F, c ≠ 0 ∧ algebraMap F K c = ((g ^ n : Kˣ) : K) := by
  have hq1 : 1 < q := one_lt_q hq
  -- `u = g^n` satisfies `u^q = u`, so it is a root of `X^q - X` and lies in the image of F
  have hupow : ((g ^ n : Kˣ) : K) ^ q = ((g ^ n : Kˣ) : K) := by
    calc ((g ^ n : Kˣ) : K) ^ q
        = ((g ^ n : Kˣ) : K) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1.le]
      _ = ((g ^ n : Kˣ) : K) * ((g ^ n : Kˣ) : K) ^ (q - 1) := pow_succ' _ _
      _ = ((g ^ n : Kˣ) : K) := by rw [gn_pow_qm1_one hn hq h3 g hg, mul_one]
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_pow_card hq hupow
  refine ⟨c, ?_, hc⟩
  intro hcon
  have h0 : ((g ^ n : Kˣ) : K) = 0 := by rw [← hc, hcon]; exact map_zero _
  exact (g ^ n).ne_zero h0

/-- Multiplying an element of `K` by a nonzero scalar from `F` does not change whether its trace
is zero. -/
theorem trace_mul_algebraMap_eq_zero {c : F} (hc0 : c ≠ 0) (x : K) :
    Algebra.trace F K (algebraMap F K c * x) = 0 ↔ Algebra.trace F K x = 0 := by
  have h2 : algebraMap F K c * x = c • x := (Algebra.smul_def c x).symm
  rw [h2, LinearMap.map_smul, smul_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  exact h.resolve_left (by intro hc'; apply hc0; simpa using hc')

end PlaneBox
