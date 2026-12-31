import Mathlib
import PlaneBox.Rep
import PlaneBox.Ker
import PlaneBox.Defs2
import PlaneBox.SingerA
import PlaneBox.SingerB

/-!
# Part (b): `card_singerSet` via the representation bijection

By `rep_bijective`, every unit of `K` is uniquely `g^k * c` with `k : ZMod n` and a unit `c`
of `F`. Multiplying by such a scalar does not change whether an element has trace 0
(`trace_mul_algebraMap_eq_zero`), so the pairs `(k, u)` with `k ∈ singerSet F g n` are in
bijection with the units of trace 0. The trace is surjective, so its kernel is a dim-2
`F`-space (`finrank_ker_trace`) with `q^2` elements; removing 0 leaves `q^2 - 1` units. Hence

`(singerSet.card) * (q - 1) = q^2 - 1 = (q + 1) * (q - 1)`,

and since `q > 1`, `card = q + 1`.
-/

namespace PlaneBox

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ}
  [NeZero n]

theorem card_singerSet_aux (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q)
    (h3 : Module.finrank F K = 3) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    (singerSet F g n).card * (Fintype.card F - 1) = q ^ 2 - 1 := by
  classical
  obtain ⟨c0, hc0, hc⟩ := gn_is_scalar hn hq h3 g hg
  -- the representation map f : ZMod n × Fˣ → Kˣ is bijective (Rep.lean)
  have hbij : Function.Bijective
      (fun p : ZMod n × Fˣ => g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2) :=
    rep_bijective hn hq h3 g hg
  -- trace-zero units correspond exactly to pairs `(k, u)` with `k ∈ singerSet`
  have key : ∀ k : ZMod n, ∀ u : Fˣ,
      Algebra.trace F K (((g ^ k.val * Units.map (algebraMap F K).toMonoidHom u : Kˣ) : K)) = 0
        ↔ k ∈ singerSet F g n := by
    intro k u
    have hval : ((((g ^ k.val *
          Units.map (algebraMap F K).toMonoidHom u : Kˣ) : Kˣ)) : K)
        = ((g ^ k.val : Kˣ) : K) * algebraMap F K (u : F) := rfl
    rw [hval, mul_comm, trace_mul_algebraMap_eq_zero (Units.ne_zero u)]
    simp only [singerSet, Finset.mem_filter, Finset.mem_univ, true_and]
  -- the subtype of pairs whose image has trace 0 is in bijection with
  -- (singerSet as a subtype) × Fˣ
  have hcong : Fintype.card {p : ZMod n × Fˣ //
        Algebra.trace F K (((g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2 : Kˣ) : K)) = 0}
      = (singerSet F g n).card * (Fintype.card F - 1) := by
    have e : {p : ZMod n × Fˣ //
          Algebra.trace F K (((g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2 : Kˣ) : K)) = 0} ≃
        {k : ZMod n // k ∈ singerSet F g n} × Fˣ := by
      refine Equiv.mk ?_ ?_ ?_ ?_
      · intro p
        exact ⟨⟨p.1.1, (key _ _).mp p.2⟩, p.1.2⟩
      · intro pk
        exact ⟨(pk.1.val, pk.2), (key pk.1.val pk.2).mpr pk.1.property⟩
      · intro a
        ext1
        rfl
      · intro b
        cases b with
        | mk s u => rfl
    rw [Fintype.card_congr e]
    rw [Fintype.card_prod]
    have hsub : Fintype.card {k : ZMod n // k ∈ singerSet F g n} = (singerSet F g n).card := by
      classical
      exact Fintype.card_coe (singerSet F g n)
    have hunitF : Fintype.card Fˣ = Fintype.card F - 1 := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_units]
    rw [hsub, hunitF]
  -- the map f sends such pairs bijectively onto the trace-zero units
  have hcardU : Fintype.card {x : Kˣ // Algebra.trace F K (x : K) = 0}
      = (singerSet F g n).card * (Fintype.card F - 1) := by
    have e2 : {p : ZMod n × Fˣ //
          Algebra.trace F K (((g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2 : Kˣ) : K)) = 0} ≃
        {x : Kˣ // Algebra.trace F K (x : K) = 0} := by
      have hb' : Function.Bijective (fun q : {p : ZMod n × Fˣ //
            Algebra.trace F K (((g ^ p.1.val * Units.map (algebraMap F K).toMonoidHom p.2 : Kˣ) : K)) = 0} =>
            ⟨g ^ q.1.1.val * Units.map (algebraMap F K).toMonoidHom q.1.2, q.2⟩) := by
        refine ⟨?inj, ?surj⟩
        · intro a b hab
          have h : ((g ^ a.1.1.val * Units.map (algebraMap F K).toMonoidHom a.1.2 : Kˣ))
              = (g ^ b.1.1.val * Units.map (algebraMap F K).toMonoidHom b.1.2 : Kˣ) := by
            simpa using congrArg Subtype.val hab
          exact Subtype.ext (hbij.injective h)
        · intro x
          obtain ⟨p, hp⟩ := hbij.surjective x.1
          refine ⟨⟨p, ?_⟩, ?_⟩
          · rw [hp]
            exact x.2
          · exact Subtype.ext hp
      exact Equiv.ofBijective _ hb'
  have hcardK : Fintype.card {x : Kˣ // Algebra.trace F K (x : K) = 0} = q ^ 2 - 1 := by
    haveI : FiniteDimensional F K := .of_finrank_eq_succ (by rw [h3])
    have hker : Module.finrank F (LinearMap.ker (Algebra.trace F K)) = 2 := finrank_ker_trace h3
    have hcardK' : Fintype.card ↥(LinearMap.ker (Algebra.trace F K)) = q ^ 2 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := ↥(LinearMap.ker (Algebra.trace F K))), hq,
        hker]
    have e3 : {y : ↥(LinearMap.ker (Algebra.trace F K)) // y ≠ 0} ≃
        {x : Kˣ // Algebra.trace F K (x : K) = 0} := by
      refine Equiv.mk ?_ ?_ ?_ ?_
      · intro y
        refine ⟨Units.mk0 (↑(y.1) : K) ?_, LinearMap.mem_ker.mp y.1.prop⟩
        intro h
        exact y.2 (Subtype.ext h)
      · intro x
        refine ⟨⟨(x.val : K), LinearMap.mem_ker.mpr x.2⟩, ?_⟩
        intro h
        have hx0 : (x.val : K) = 0 := Subtype.ext h
        exact Units.ne_zero x.val hx0
      · intro a
        refine Units.ext ?_
        rfl
      · intro b
        refine Subtype.ext ?_
        exact Units.ext rfl
    rw [Fintype.card_congr e3.symm]
    have hne : Fintype.card {y : ↥(LinearMap.ker (Algebra.trace F K)) // y ≠ 0}
        = Fintype.card ↥(LinearMap.ker (Algebra.trace F K)) - 1 := by
      classical
      have e4 : {y : ↥(LinearMap.ker (Algebra.trace F K)) // y ≠ 0} ≃
          {y : ↥(LinearMap.ker (Algebra.trace F K)) // False} := by
        refine Equiv.mk ?_ ?_ ?_ ?_
        · intro y; exact ⟨⟨y.1.val, y.2.elim⟩, y.2.elim⟩
        · intro z; exact ⟨⟨z.1.val, fun h => absurd h z.2⟩, fun h => absurd h z.2⟩
        · intro y; rfl
        · intro z; cases z.2
      rw [Fintype.card_congr e4, Fintype.card_of_isEmpty]
    rw [hne, hcardK']
  have hprod : (singerSet F g n).card * (Fintype.card F - 1) = q ^ 2 - 1 :=
    card_singerSet_aux hn hq h3 g hg
  rw [hq] at hprod
  have hq2 : 2 ≤ q := by
    haveI : Nontrivial F := inferInstance
    have : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    omega
  have hq1 : 0 < q - 1 := by omega
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    subst hm
    have h1 : (m + 2) ^ 2 = (m + 3) * (m + 1) + 1 := by ring_nf
    omega
  have hcanc : (singerSet F g n).card = q + 1 :=
    Nat.eq_of_mul_eq_mul_right hq1 (hprod.symm.trans hsq)
  exact hcanc

end PlaneBox
