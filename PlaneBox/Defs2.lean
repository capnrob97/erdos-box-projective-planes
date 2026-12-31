import PlaneBox.Defs

/-!
# The Singer set: definition (FROZEN — do not edit)

Written by Claude for Rob Foster. `K` is a field of degree 3 over the finite field `F`, and `g` is a
unit of `K`. The set holds the exponents `k` modulo `n` for which `g ^ k` has trace 0.
-/

namespace PlaneBox

open Classical in
/-- The exponents `k` modulo `n` for which the trace of `g ^ k` is 0. -/
noncomputable def singerSet (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K] (g : Kˣ)
    (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun k => Algebra.trace F K ((g ^ k.val : Kˣ) : K) = 0

end PlaneBox
