import PlaneBox.Rect

/-!
# One more empty column
-/

namespace PlaneBox

/-- The same places in a table with one more (empty) column at the end. -/
def widen {b c : ℕ} (P : Finset (Fin b × Fin c)) : Finset (Fin b × Fin (c + 1)) :=
  P.map ⟨fun p => (p.1, p.2.castSucc), by
    intro p q h
    rw [Prod.ext_iff] at h ⊢
    exact ⟨h.1, Fin.castSucc_injective c h.2⟩⟩

/-- A place is in the wider table exactly when it comes from a place of the old one. -/
theorem mem_widen {b c : ℕ} (P : Finset (Fin b × Fin c)) (x : Fin b) (y : Fin (c + 1)) :
    (x, y) ∈ widen P ↔ ∃ z : Fin c, z.castSucc = y ∧ (x, z) ∈ P := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_map.mp h
    have ⟨hx, hy⟩ := (Prod.ext_iff).mp he
    have heq : p = (x, p.2) := Prod.ext hx rfl
    refine ⟨p.2, hy, ?_⟩
    rw [heq] at hp
    exact hp
  · intro h
    obtain ⟨z, hz, hpz⟩ := h
    exact Finset.mem_map.mpr ⟨(x, z), hpz, Prod.ext rfl hz⟩

theorem card_widen {b c : ℕ} (P : Finset (Fin b × Fin c)) : (widen P).card = P.card := by
  simp [widen]

theorem disjoint_widen {b c : ℕ} (P Q : Finset (Fin b × Fin c)) (h : Disjoint P Q) :
    Disjoint (widen P) (widen Q) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
  intro hQ
  obtain ⟨q, hq, hq'⟩ := Finset.mem_map.mp hQ
  have hpair : (q.1, q.2.castSucc) = (p.1, p.2.castSucc) := hq'
  rw [Prod.mk.injEq] at hpair
  obtain ⟨h1, h2⟩ := hpair
  have h3 : q.2 = p.2 := Fin.castSucc_injective c h2
  have hpq : p = q := Prod.ext h1.symm h3.symm
  rw [← hpq] at hq
  exact Finset.disjoint_left.mp h hp hq

theorem rectFree_widen {b c : ℕ} (P : Finset (Fin b × Fin c)) (h : RectFree2 P) :
    RectFree2 (widen P) := by
  intro x₁ x₂ y₁ y₂ hlt hy hrect
  obtain ⟨hA, hB, hC, hD⟩ := hrect
  obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hA
  obtain ⟨b, hb, heb⟩ := Finset.mem_map.mp hB
  obtain ⟨c', hc, hec⟩ := Finset.mem_map.mp hC
  obtain ⟨d, hd, hed⟩ := Finset.mem_map.mp hD
  have hea' : (a.1, a.2.castSucc) = (x₁, y₁) := hea
  have heb' : (b.1, b.2.castSucc) = (x₁, y₂) := heb
  have hec' : (c'.1, c'.2.castSucc) = (x₂, y₁) := hec
  have hed' : (d.1, d.2.castSucc) = (x₂, y₂) := hed
  rw [Prod.mk.injEq] at hea' heb' hec' hed'
  obtain ⟨ha1, ha2⟩ := hea'
  obtain ⟨hb1, hb2⟩ := heb'
  obtain ⟨hc1, hc2⟩ := hec'
  obtain ⟨hd1, hd2⟩ := hed'
  have heq_ac : a.2 = c'.2 := Fin.castSucc_injective c (ha2.trans hc2.symm)
  have heq_bd : b.2 = d.2 := Fin.castSucc_injective c (hb2.trans hd2.symm)
  have hab : a.2 < b.2 := by
    rw [← Fin.castSucc_lt_castSucc_iff, ha2, hb2]
    exact hy
  have e1 : a = (x₁, a.2) := Prod.ext ha1 rfl
  have e2 : b = (x₁, b.2) := Prod.ext hb1 rfl
  have e3 : c' = (x₂, a.2) := Prod.ext hc1 heq_ac.symm
  have e4 : d = (x₂, b.2) := Prod.ext hd1 heq_bd.symm
  have m1 : (x₁, a.2) ∈ P := by rw [← e1]; exact ha
  have m2 : (x₁, b.2) ∈ P := by rw [← e2]; exact hb
  have m3 : (x₂, a.2) ∈ P := by rw [← e3]; exact hc
  have m4 : (x₂, b.2) ∈ P := by rw [← e4]; exact hd
  exact h x₁ x₂ (a.2) (b.2) hlt hab ⟨m1, m2, m3, m4⟩

end PlaneBox
