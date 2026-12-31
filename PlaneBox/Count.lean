import Mathlib
import PlaneBox.Defs2
import PlaneBox.SingerB
import PlaneBox.Rep
import PlaneBox.Ker

/-!
# Counting the units of K with trace 0 (Stage 2 helper for `card_singerSet`)

Two counts of the same finite set: by the representation bijection (`rep_bijective`),
and via the dimension-2 trace-zero subspace (`card_ker_trace`). Together they give
`(singerSet F g n).card * (q - 1) = q^2 - 1`, so part (b) is arithmetic.
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

/-- For a pair `(k, u)`, the value `g^k * c` has trace 0 exactly when `k` lies in the Singer set. -/
theorem trace_zero_iff_mem_singerSet (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (k : ZMod n) (u : Fˣ) :
    Algebra.trace F K (((g ^ k.val * Units.map (algebraMap F K).toMonoidHom u : Kˣ) : K)) = 0 ↔
      k ∈ singerSet F g n := by
  -- normalize the coercion of the unit product to a scalar times an element, with the scalar first
  have hmap : ((Units.map (algebraMap F K).toMonoidHom u : Kˣ) : K)
      = algebraMap F K (u : F) := rfl
  have hnorm : ((g ^ k.val * Units.map (algebraMap F K).toMonoidHom u : Kˣ) : K)
      = algebraMap F K (u : F) * ((g ^ k.val : Kˣ) : K) := by
    rw [Units.val_mul, hmap, mul_comm]
  simp only [hnorm]
  rw [trace_mul_algebraMap_eq_zero (Units.ne_zero u)]
  simp only [singerSet, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Count the units of K with trace 0 by their representation: one k of the Singer set, one unit of F. -/
theorem card_trace_zero_units (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0)).card
      = (singerSet F g n).card * (q - 1) := by
  classical -- DecidableEq on the finite fields, hence Finset instances on units and ZMod
  let f : ZMod n × Fˣ → Kˣ := fun p => g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2
  obtain ⟨hinj, hsurj⟩ := rep_bijective hn hq h3 g hg
  -- the image of `singerSet ×ˢ univ` under f is exactly the trace-0 filter
  have himage : (singerSet F g n ×ˢ Finset.univ).image f =
      Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (trace_zero_iff_mem_singerSet hn hq h3 g hg _ _).mpr ((Finset.mem_product.mp hp).1)
    · intro hx
      obtain ⟨p, rfl⟩ := hsurj x
      refine ⟨p, Finset.mem_product.mpr ⟨?_, Finset.mem_univ p.2⟩, rfl⟩
      simpa [singerSet] using
        (trace_zero_iff_mem_singerSet hn hq h3 g hg p.1 p.2).mp hx
  -- counting the image via injectivity, and the product of cards
  have hU : (Finset.univ : Finset Fˣ).card = q - 1 := by
    classical
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hq]
  calc (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0)).card
      = ((singerSet F g n ×ˢ Finset.univ).image f).card := by rw [himage]
    _ = (singerSet F g n ×ˢ Finset.univ).card := Finset.card_image_of_injective _ hinj
    _ = (singerSet F g n).card * (Finset.univ : Finset Fˣ).card := by rw [Finset.card_product]
    _ = (singerSet F g n).card * (q - 1) := by rw [hU]

open Classical in
/-- Count the same units with the dimension of the kernel: all q^2 elements with trace 0, without 0. -/
theorem card_trace_zero_units_add_one (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3) :
    (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0)).card + 1 = q ^ 2 := by
  classical -- DecidableEq on the finite fields, hence Finset instances on units and K
  -- `Units.val` is injective: the filter maps onto trace-0 elements ≠ 0 of K
  have hkey : (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0)).image (Units.val : Kˣ → K)
      = Finset.univ.filter (fun y : K => Algebra.trace F K y = 0 ∧ y ≠ 0) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have htr : Algebra.trace F K y = 0 := by rw [← hxy]; exact hx
      refine ⟨htr, fun h => ?_⟩
      rw [← hxy] at h
      exact Units.ne_zero x h
    · intro hy
      refine ⟨Units.mk0 y hy.2, ?_, rfl⟩
      simpa using hy.1
  -- the trace-0 elements of K number q^2 (kernel of the trace has finrank 2)
  have hcardK : (Finset.univ.filter (fun y : K => Algebra.trace F K y = 0)).card = q ^ 2 := by
    classical
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine (Nat.card_congr ?_).trans (card_ker_trace hq h3)
    exact Equiv.mk
      (fun x => ⟨x.1, LinearMap.mem_ker.mpr ((Finset.mem_filter.mp x.2).2)⟩)
      (fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp y.2⟩⟩)
      (fun _ => rfl) (fun _ => rfl)
  -- filter with `y ≠ 0` is the trace-0 filter without 0; then count via erase and add one
  have h0 : (0 : K) ∈ Finset.univ.filter (fun y : K => Algebra.trace F K y = 0) := by simp [map_zero]
  calc (Finset.univ.filter (fun x : Kˣ => Algebra.trace F K (x : K) = 0)).card + 1
      = ((Finset.univ.filter (fun y : K => Algebra.trace F K y = 0 ∧ y ≠ 0)).card) + 1 := by rw [← hkey, Finset.card_image_of_injective _ Units.val_injective]
    _ = ((Finset.univ.filter (fun y : K => Algebra.trace F K y = 0)).erase 0).card + 1 := by
      congr 2
      ext y
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    _ = (Finset.univ.filter (fun y : K => Algebra.trace F K y = 0)).card :=
        Finset.card_erase_add_one h0
    _ = q ^ 2 := hcardK

end PlaneBox