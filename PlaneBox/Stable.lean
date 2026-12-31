import Mathlib

/-! Proved by Floyd (30 Dec 2026), checked by Claude. -/

namespace PlaneBox

/-- In a field K of dimension 3 over F, a 2-dimensional subspace W with h * W inside W is only possible for h in F. -/
theorem mem_range_of_stable {F K : Type*} [Field F] [Field K] [Algebra F K]
    (h3 : Module.finrank F K = 3) (W : Submodule F K) (hW : Module.finrank F W = 2)
    (h : K) (hs : ∀ w ∈ W, h * w ∈ W) : h ∈ Set.range (algebraMap F K) := by
  -- A = { x : K | x stabilizes W } is a subalgebra of K.
  let sset : Set K := { x | ∀ w ∈ W, x * w ∈ W }
  have h0 : (0 : K) ∈ sset := by
    intro w hw
    simpa using W.zero_mem
  have h1 : (1 : K) ∈ sset := by
    intro w hw
    simpa using hw
  have hadd : ∀ {x y}, x ∈ sset → y ∈ sset → x + y ∈ sset := by
    intro x y hx hy w hw
    rw [add_mul]
    exact W.add_mem (hx w hw) (hy w hw)
  have hmul : ∀ {x y}, x ∈ sset → y ∈ sset → x * y ∈ sset := by
    intro x y hx hy w hw
    rw [mul_assoc]
    exact hx (y * w) (hy w hw)
  have halg (r : F) : algebraMap F K r ∈ sset := by
    intro w hw
    simpa [← Algebra.smul_def] using W.smul_mem r hw
  let A : Subalgebra F K :=
    { carrier := sset
      one_mem' := h1
      mul_mem' := hmul
      zero_mem' := h0
      add_mem' := hadd
      algebraMap_mem' := halg }
  have hAmem : h ∈ A := by
    simpa [A, sset] using hs
  -- Dimension 3 is prime, so the subalgebra lattice is a simple order.
  have hp : (Module.finrank F K).Prime := by
    rw [h3]
    exact Nat.prime_three
  have hIso : IsSimpleOrder (Subalgebra F K) :=
    Subalgebra.isSimpleOrder_of_finrank_prime F K hp
  obtain hA | hA := hIso.eq_bot_or_eq_top A
  · -- A = ⊥: h is in F.
    have hx : h ∈ (⊥ : Subalgebra F K) := by
      rw [← hA]
      exact hAmem
    exact (Algebra.mem_bot).mp hx
  · -- A = ⊤: then W = ⊤, contradicting the dimensions.
    have hWnbot : W ≠ (⊥ : Submodule F K) := by
      intro h
      rw [h, finrank_bot] at hW
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWnbot
    -- every element of K stabilizes W
    have hstab (x : K) (w' : K) (hw' : w' ∈ W) : x * w' ∈ W := by
      have hx : x ∈ A := by
        rw [hA]
        exact Algebra.mem_top
      have hxs : ∀ w ∈ W, x * w ∈ W := by
        simpa [A, sset] using hx
      exact hxs w' hw'
    -- every y in K is (y * w⁻¹) * w, hence in W
    have hWtop : W = (⊤ : Submodule F K) := by
      apply Submodule.ext
      intro y
      constructor
      · intro _; exact Submodule.mem_top
      · intro _
        have hy : (y * w⁻¹) * w = y := by
          field_simp [hw0]
        have : (y * w⁻¹) * w ∈ W := hstab (y * w⁻¹) w hw
        rwa [← hy]
    rw [hWtop] at hW
    rw [finrank_top] at hW
    rw [h3] at hW
    omega

end PlaneBox

