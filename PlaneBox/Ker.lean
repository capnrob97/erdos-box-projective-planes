import Mathlib

/-!
# The trace-zero subspace has dimension 2 (Stage 2 helper)

The trace `Algebra.trace F K : K →ₗ[F] F` is linear and surjective (the trace form of a
separable extension is nondegenerate, so the trace map is nonzero; its range is an F-subspace
of F, hence all of F). Rank-nullity then gives ker dimension `3 - 1 = 2`.
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The elements of `K` with trace 0 form an F-space of dimension 2. -/
theorem finrank_ker_trace (h3 : Module.finrank F K = 3) :
    Module.finrank F (LinearMap.ker (Algebra.trace F K)) = 2 := by
  haveI : FiniteDimensional F K := .of_finrank_eq_succ (by rw [h3])
  have hsurj : Function.Surjective (Algebra.trace F K) := Algebra.trace_surjective (K := F) (L := K)
  -- range = ⊤ since surjective, so its finrank is that of `F`, namely 1
  have hrng : Module.finrank F (LinearMap.range (Algebra.trace F K)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, CommSemiring.finrank_self]
  -- rank-nullity
  have hrnk : Module.finrank F (LinearMap.range (Algebra.trace F K)) +
      Module.finrank F (LinearMap.ker (Algebra.trace F K)) = Module.finrank F K :=
    LinearMap.finrank_range_add_finrank_ker _
  rw [h3] at hrnk
  omega

/-- The trace-zero subspace has `q^2` elements when `F` has `q`. -/
theorem card_ker_trace (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) :
    Nat.card ↥(LinearMap.ker (Algebra.trace F K)) = q ^ 2 := by
  haveI : FiniteDimensional F K := .of_finrank_eq_succ (by rw [h3])
  have hker : Module.finrank F (LinearMap.ker (Algebra.trace F K)) = 2 := finrank_ker_trace h3
  haveI : Fintype ↥(LinearMap.ker (Algebra.trace F K)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hq, hker]

end PlaneBox
