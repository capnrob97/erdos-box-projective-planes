import Mathlib
import PlaneBox.Defs
import PlaneBox.Help1

/-! # Part (a): the upper bound `card_le_plane`, by double counting -/

namespace PlaneBox

open Finset

variable {n q a : ℕ}

/-- The layers filled at a place. -/
def Lset (S : Finset (Fin a × Fin n × Fin n)) (p : Fin n × Fin n) : Finset (Fin a) :=
  (univ : Finset (Fin a)).filter fun i => (i, p.1, p.2) ∈ S

lemma mem_Lset {S : Finset (Fin a × Fin n × Fin n)} {p : Fin n × Fin n} {i : Fin a} :
    i ∈ Lset S p ↔ (i, p.1, p.2) ∈ S := by
  simp only [Lset, mem_filter, mem_univ, true_and]

/-- The places where both layer `i` and layer `j` are filled. -/
def pairPlaces (S : Finset (Fin a × Fin n × Fin n)) (i j : Fin a) :
    Finset (Fin n × Fin n) :=
  (univ : Finset (Fin n × Fin n)).filter fun p => (i, p.1, p.2) ∈ S ∧ (j, p.1, p.2) ∈ S

lemma mem_pairPlaces {S : Finset (Fin a × Fin n × Fin n)} {i j : Fin a}
    {p : Fin n × Fin n} :
    p ∈ pairPlaces S i j ↔ (i, p.1, p.2) ∈ S ∧ (j, p.1, p.2) ∈ S := by
  simp only [pairPlaces, mem_filter, mem_univ, true_and]

/-- Pointwise estimate: `h ≤ 1 + C(h, 2)`. -/
lemma le_one_add_choose_two (h : ℕ) : h ≤ 1 + h.choose 2 := by
  rcases h with _ | _ | k
  · decide
  · decide
  · have e : (k + 2).choose 2 = (k + 2) * (k + 1) / 2 := Nat.choose_two_right _
    rw [e]
    have hle : 2 * (k + 1) ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
    have hd := Nat.div_le_div_right (c := 2) hle
    rw [Nat.mul_div_cancel_left _ (by decide : (0:ℕ) < 2)] at hd
    omega

/-- For `i ≠ j`, the places where both layers are filled form a rectangle-free set. -/
lemma rectfree_pairPlaces (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    {i j : Fin a} (hij : i ≠ j) :
    ∀ y₁ y₂ z₁ z₂, y₁ < y₂ → z₁ < z₂ →
      ¬((y₁, z₁) ∈ pairPlaces S i j ∧ (y₁, z₂) ∈ pairPlaces S i j ∧
        (y₂, z₁) ∈ pairPlaces S i j ∧ (y₂, z₂) ∈ pairPlaces S i j) := by
  intro y₁ y₂ z₁ z₂ hy hz ⟨h11, h12, h21, h22⟩
  rcases lt_trichotomy i j with hij' | hij' | hij'
  · exact hS ⟨i, j, y₁, y₂, z₁, z₂, hij', hy, hz,
      (mem_pairPlaces.mp h11).1, (mem_pairPlaces.mp h12).1,
      (mem_pairPlaces.mp h21).1, (mem_pairPlaces.mp h22).1,
      (mem_pairPlaces.mp h11).2, (mem_pairPlaces.mp h12).2,
      (mem_pairPlaces.mp h21).2, (mem_pairPlaces.mp h22).2⟩
  · exact hij hij'
  · exact hS ⟨j, i, y₁, y₂, z₁, z₂, hij', hy, hz,
      (mem_pairPlaces.mp h11).2, (mem_pairPlaces.mp h12).2,
      (mem_pairPlaces.mp h21).2, (mem_pairPlaces.mp h22).2,
      (mem_pairPlaces.mp h11).1, (mem_pairPlaces.mp h12).1,
      (mem_pairPlaces.mp h21).1, (mem_pairPlaces.mp h22).1⟩

/-- Each pair-of-layers set has at most n(q+1) places. -/
lemma card_pairPlaces_le (hn : n = q ^ 2 + q + 1)
    {S : Finset (Fin a × Fin n × Fin n)} (hS : ¬ HasBox3 S)
    {i j : Fin a} (hij : i ≠ j) :
    #(pairPlaces S i j) ≤ n * (q + 1) := by
  have hn0 : NeZero n := ⟨by rw [hn]; omega⟩
  exact kst_bound hn (pairPlaces S i j) (rectfree_pairPlaces S hS hij)

/-- The cells, counted place by place: `#S = Σ_p #(Lset S p)`. -/
lemma card_eq_sum_card_Lset (S : Finset (Fin a × Fin n × Fin n)) :
    #S = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) := by
  -- #S = Σ_p #{x ∈ S | x.2 = p}, via fibers over the places.
  have hfib : ∀ (p : Fin n × Fin n),
      #{x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} = #(Lset S p) := by
    intro p
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      have hx' : x ∈ ({x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} : Finset (Fin a × Fin n × Fin n)) := hx
      rw [mem_filter] at hx'
      obtain ⟨hxS, hxeq⟩ := hx'
      have e1 : x.2.1 = p.1 := hxeq.1
      have e2 : x.2.2 = p.2 := hxeq.2
      refine mem_Lset.mpr ?_
      -- goal: (x.1, p.1, p.2) ∈ S
      have key : (x.1, p.1, p.2) ∈ S := by
        rw [← e1, ← e2]
        exact hxS
      exact key
    · intro x₁ hx₁ x₂ hx₂ h
      rw [mem_filter] at hx₁ hx₂
      obtain ⟨_, e1, e2⟩ := hx₁
      obtain ⟨_, f1, f2⟩ := hx₂
      have cx1 : x₁ = (x₁.1, p.1, p.2) := Prod.ext rfl (Prod.ext e1 e2)
      have cx2 : x₂ = (x₂.1, p.1, p.2) := Prod.ext rfl (Prod.ext f1 f2)
      rw [cx1, cx2]
      have h' : x₁.1 = x₂.1 := h
      rw [h']
    · intro b hb
      have hb' : (b, p.1, p.2) ∈ S := by simpa [Lset] using hb
      exact ⟨(b, p.1, p.2), mem_filter.mpr ⟨hb', rfl, rfl⟩, rfl⟩
  have hfib' : ∀ p ∈ (univ : Finset (Fin n × Fin n)),
      #{y ∈ S | (y.2.1, y.2.2) = (p.1, p.2)}
        = #{x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} := by
    intro p _
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hp, hS⟩; rw [Prod.mk.injEq] at hS; exact ⟨hp, hS.1, hS.2⟩
    · rintro ⟨hS, h1, h2⟩; exact ⟨hS, Prod.ext h1 h2⟩
  calc (#S : ℕ)
      = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #{y ∈ S | (y.2.1, y.2.2) = (p.1, p.2)} := by
        exact Finset.card_eq_sum_card_fiberwise
          (f := fun (x : Fin a × Fin n × Fin n) => (x.2.1, x.2.2))
          (s := S)
          (t := (univ : Finset (Fin n × Fin n)))
          (fun _ _ => Finset.mem_univ _)
    _ = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #{x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} := by
        refine sum_congr rfl fun p _ => hfib' p ‹_›
    _ = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) := by
        refine sum_congr rfl fun p _ => hfib p

/-- The number of layer pairs filled at a place is `C(#(Lset S p), 2)`. -/
lemma card_bipartitePlaces_eq {S : Finset (Fin a × Fin n × Fin n)}
    {p : Fin n × Fin n} :
    #(((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
        (fun (q : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p)
      = Nat.choose #(Lset S p) 2 := by
  have heq : ((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
        (fun (q : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p
      = (Lset S p).powersetCard 2 := by
    ext x
    simp only [mem_bipartiteAbove, mem_powersetCard]
    constructor
    · rintro ⟨hpw, hfill⟩
      refine ⟨?_, hpw.2⟩
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfill i hi⟩
    · rintro ⟨hsub, hxcard⟩
      refine ⟨⟨fun _ _ => Finset.mem_univ _, hxcard⟩, ?_⟩
      intro i hi
      exact (Finset.mem_filter.mp (hsub hi)).2
  rw [heq, card_powersetCard]

/-- Double counting: `Σ_p C(#(Lset S p), 2)` equals the sum over layer pairs of their shared places. -/
lemma sum_choose_card_Lset_eq_sum_pairPlaces (S : Finset (Fin a × Fin n × Fin n)) :
    ∑ p ∈ (univ : Finset (Fin n × Fin n)), Nat.choose #(Lset S p) 2
      = ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin n × Fin n)).bipartiteBelow
              (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S) ij) := by
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin n × Fin n)))
    (t := (univ : Finset (Fin a)).powersetCard 2)
    (r := fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S)
  have key' : ∑ p ∈ (univ : Finset (Fin n × Fin n)), Nat.choose #(Lset S p) 2
      = ∑ p ∈ (univ : Finset (Fin n × Fin n)),
          #(((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
              (fun (q : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p) := by
    refine sum_congr rfl ?_
    intro p _
    exact (card_bipartitePlaces_eq).symm
  rw [key', key]

/-- Main theorem (a): the upper bound. -/
theorem card_le_plane (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S) :
    S.card ≤ n ^ 2 + a.choose 2 * (n * (q + 1)) := by
  have hbound : ∀ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
      #((univ : Finset (Fin n × Fin n)).bipartiteBelow
          (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S) ij)
        ≤ n * (q + 1) := by
    intro ij hij
    rw [mem_powersetCard] at hij
    obtain ⟨_, hcard⟩ := hij
    obtain ⟨i, j, hinj, hijij⟩ := (card_eq_two).mp hcard
    subst hijij
    have him : i ∈ ({i, j} : Finset (Fin a)) := by simp
    have hjm : j ∈ ({i, j} : Finset (Fin a)) := by simp
    have heq : ((univ : Finset (Fin n × Fin n)).bipartiteBelow
          (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j})
        = pairPlaces S i j := by
      ext p
      simp only [mem_bipartiteBelow, mem_univ, true_and, mem_pairPlaces]
      constructor
      · intro h; exact ⟨h i him, h j hjm⟩
      · rintro ⟨h1, h2⟩ k hk
        have : k = i ∨ k = j := by simpa using hk
        rcases this with rfl | rfl
        · exact h1
        · exact h2
    rw [heq]
    exact card_pairPlaces_le hn hS hinj
  calc #S = ∑ p ∈ (univ : Finset (Fin n × Fin n)), #(Lset S p) := card_eq_sum_card_Lset S
    _ ≤ ∑ p ∈ (univ : Finset (Fin n × Fin n)), (1 + Nat.choose #(Lset S p) 2) := by
      refine sum_le_sum fun p _ => le_one_add_choose_two _
    _ = (n * n : ℕ) + ∑ p ∈ (univ : Finset (Fin n × Fin n)), Nat.choose #(Lset S p) 2 := by
      have hconst : ∑ p ∈ (univ : Finset (Fin n × Fin n)), (1 : ℕ) = n * n := by
        rw [sum_const_nat (fun _ _ => rfl)]
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin, mul_one]
      rw [sum_add_distrib, hconst]
    _ = (n * n : ℕ) + ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin n × Fin n)).bipartiteBelow
              (fun (p : Fin n × Fin n) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij) := by
      rw [sum_choose_card_Lset_eq_sum_pairPlaces]
    _ ≤ (n * n : ℕ) + #((univ : Finset (Fin a)).powersetCard 2) * (n * (q + 1)) := by
      refine Nat.add_le_add_left ?_ _
      calc ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2, _
          ≤ ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, n * (q + 1) := by
            refine sum_le_sum ?_
            intro ij hij; exact hbound ij hij
        _ = #((univ : Finset (Fin a)).powersetCard 2) * (n * (q + 1)) := sum_const_nat (fun _ _ => rfl)
    _ = n ^ 2 + a.choose 2 * (n * (q + 1)) := by
      have hchoose : #((univ : Finset (Fin a)).powersetCard 2) = a.choose 2 := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [hchoose]
      ring

end PlaneBox