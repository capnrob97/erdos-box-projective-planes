import PlaneBox.Exact

/-!
# Stage 8: blocks with any two sides

The same results as in stages 6 and 7, now for `a` layers of a table with `b` rows and `c` columns.
-/

namespace PlaneBox

/-- A set of places in a table with `b` rows and `c` columns without a rectangle. -/
def RectFree2 {b c : ℕ} (P : Finset (Fin b × Fin c)) : Prop :=
  ∀ x₁ x₂ y₁ y₂, x₁ < x₂ → y₁ < y₂ →
    ¬ ((x₁, y₁) ∈ P ∧ (x₁, y₂) ∈ P ∧ (x₂, y₁) ∈ P ∧ (x₂, y₂) ∈ P)

open Finset Classical

section StageA

variable {a b c M : ℕ}

/-- The layers filled at a place, for tables with `b` rows and `c` columns. -/
def Lset2 (S : Finset (Fin a × Fin b × Fin c)) (p : Fin b × Fin c) : Finset (Fin a) :=
  (univ : Finset (Fin a)).filter fun i => (i, p.1, p.2) ∈ S

lemma mem_Lset2 {S : Finset (Fin a × Fin b × Fin c)} {p : Fin b × Fin c} {i : Fin a} :
    i ∈ Lset2 S p ↔ (i, p.1, p.2) ∈ S := by
  simp only [Lset2, mem_filter, mem_univ, true_and]

/-- The places where both layers `i` and `j` are filled. -/
def pairPlaces2 (S : Finset (Fin a × Fin b × Fin c)) (i j : Fin a) :
    Finset (Fin b × Fin c) :=
  (univ : Finset (Fin b × Fin c)).filter fun p => (i, p.1, p.2) ∈ S ∧ (j, p.1, p.2) ∈ S

lemma mem_pairPlaces2 {S : Finset (Fin a × Fin b × Fin c)} {i j : Fin a}
    {p : Fin b × Fin c} :
    p ∈ pairPlaces2 S i j ↔ (i, p.1, p.2) ∈ S ∧ (j, p.1, p.2) ∈ S := by
  simp only [pairPlaces2, mem_filter, mem_univ, true_and]

/-- For `i ≠ j`, the places where both layers are filled form a rectangle-free set: a rectangle
there would be a box in `S`. -/
lemma rectfree_pairPlaces2 (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S)
    {i j : Fin a} (hij : i ≠ j) : RectFree2 (pairPlaces2 S i j) := by
  intro y₁ y₂ z₁ z₂ hy hz ⟨h11, h12, h21, h22⟩
  rcases lt_trichotomy i j with hij' | hij' | hij'
  · exact hS ⟨i, j, y₁, y₂, z₁, z₂, hij', hy, hz,
      (mem_pairPlaces2.mp h11).1, (mem_pairPlaces2.mp h12).1,
      (mem_pairPlaces2.mp h21).1, (mem_pairPlaces2.mp h22).1,
      (mem_pairPlaces2.mp h11).2, (mem_pairPlaces2.mp h12).2,
      (mem_pairPlaces2.mp h21).2, (mem_pairPlaces2.mp h22).2⟩
  · exact hij hij'
  · exact hS ⟨j, i, y₁, y₂, z₁, z₂, hij', hy, hz,
      (mem_pairPlaces2.mp h11).2, (mem_pairPlaces2.mp h12).2,
      (mem_pairPlaces2.mp h21).2, (mem_pairPlaces2.mp h22).2,
      (mem_pairPlaces2.mp h11).1, (mem_pairPlaces2.mp h12).1,
      (mem_pairPlaces2.mp h21).1, (mem_pairPlaces2.mp h22).1⟩

/-- Each pair-of-layers set has at most `M` places. -/
lemma card_pairPlaces2_le (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    {S : Finset (Fin a × Fin b × Fin c)} (hS : ¬ HasBox3 S)
    {i j : Fin a} (hij : i ≠ j) :
    #(pairPlaces2 S i j) ≤ M :=
  hM _ (rectfree_pairPlaces2 S hS hij)

/-- The cells, counted place by place: `#S = Σ_p #(Lset2 S p)`. -/
lemma card_eq_sum_card_Lset2 (S : Finset (Fin a × Fin b × Fin c)) :
    #S = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #(Lset2 S p) := by
  -- #S = Σ_p #{x ∈ S | x.2 = p}, via fibers over the places.
  have hfib : ∀ (p : Fin b × Fin c),
      #{x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} = #(Lset2 S p) := by
    intro p
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      have hx' : x ∈ ({x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} : Finset (Fin a × Fin b × Fin c)) := hx
      rw [mem_filter] at hx'
      obtain ⟨hxS, hxeq⟩ := hx'
      have e1 : x.2.1 = p.1 := hxeq.1
      have e2 : x.2.2 = p.2 := hxeq.2
      refine mem_Lset2.mpr ?_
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
      have hb' : (b, p.1, p.2) ∈ S := by simpa [Lset2] using hb
      exact ⟨(b, p.1, p.2), mem_filter.mpr ⟨hb', rfl, rfl⟩, rfl⟩
  have hfib' : ∀ p ∈ (univ : Finset (Fin b × Fin c)),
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
      = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #{y ∈ S | (y.2.1, y.2.2) = (p.1, p.2)} := by
        exact Finset.card_eq_sum_card_fiberwise
          (f := fun (x : Fin a × Fin b × Fin c) => (x.2.1, x.2.2))
          (s := S)
          (t := (univ : Finset (Fin b × Fin c)))
          (fun _ _ => Finset.mem_univ _)
    _ = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #{x ∈ S | x.2.1 = p.1 ∧ x.2.2 = p.2} := by
        refine sum_congr rfl fun p _ => hfib' p ‹_›
    _ = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #(Lset2 S p) := by
        refine sum_congr rfl fun p _ => hfib p

/-- The number of layer pairs filled at a place is `C(#(Lset2 S p), 2)`. -/
lemma card_bipartitePlaces_eq2 {S : Finset (Fin a × Fin b × Fin c)}
    {p : Fin b × Fin c} :
    #(((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
        (fun (q : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p)
      = Nat.choose #(Lset2 S p) 2 := by
  have heq : ((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
        (fun (q : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p
      = (Lset2 S p).powersetCard 2 := by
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

/-- Double counting: `Σ_p C(#(Lset2 S p), 2)` equals the sum over layer pairs of their shared
places. -/
lemma sum_choose_card_Lset2_eq_sum_pairPlaces2 (S : Finset (Fin a × Fin b × Fin c)) :
    ∑ p ∈ (univ : Finset (Fin b × Fin c)), Nat.choose #(Lset2 S p) 2
      = ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin b × Fin c)).bipartiteBelow
              (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S) ij) := by
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin b × Fin c)))
    (t := (univ : Finset (Fin a)).powersetCard 2)
    (r := fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S)
  have key' : ∑ p ∈ (univ : Finset (Fin b × Fin c)), Nat.choose #(Lset2 S p) 2
      = ∑ p ∈ (univ : Finset (Fin b × Fin c)),
          #(((univ : Finset (Fin a)).powersetCard 2).bipartiteAbove
              (fun (q : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, q.1, q.2) ∈ S) p) := by
    refine sum_congr rfl ?_
    intro p _
    exact (card_bipartitePlaces_eq2).symm
  rw [key', key]

end StageA

/-- (a) If a table without a rectangle has at most `M` places, then a block without a box has at
most `b c + C(a,2) M` cells. -/
theorem card_le_tables {a b c M : ℕ} (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    S.card ≤ b * c + a.choose 2 * M := by
  have hbound : ∀ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
      #((univ : Finset (Fin b × Fin c)).bipartiteBelow
          (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ i ∈ ij, (i, p.1, p.2) ∈ S) ij)
        ≤ M := by
    intro ij hij
    rw [mem_powersetCard] at hij
    obtain ⟨_, hcard⟩ := hij
    obtain ⟨i, j, hinj, hijij⟩ := (card_eq_two).mp hcard
    subst hijij
    have heq : ((univ : Finset (Fin b × Fin c)).bipartiteBelow
          (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j})
        = pairPlaces2 S i j := by
      ext p
      simp only [mem_bipartiteBelow, mem_univ, true_and, mem_pairPlaces2]
      constructor
      · intro h; exact ⟨h i (by simp), h j (by simp)⟩
      · rintro ⟨h1, h2⟩ k hk
        have : k = i ∨ k = j := by simpa using hk
        rcases this with rfl | rfl
        · exact h1
        · exact h2
    rw [heq]
    exact card_pairPlaces2_le hM hS hinj
  calc #S = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #(Lset2 S p) := card_eq_sum_card_Lset2 S
    _ ≤ ∑ p ∈ (univ : Finset (Fin b × Fin c)), (1 + Nat.choose #(Lset2 S p) 2) := by
      refine sum_le_sum fun p _ => le_one_add_choose_two _
    _ = (b * c : ℕ) + ∑ p ∈ (univ : Finset (Fin b × Fin c)), Nat.choose #(Lset2 S p) 2 := by
      have hconst : ∑ p ∈ (univ : Finset (Fin b × Fin c)), (1 : ℕ) = b * c := by
        rw [sum_const_nat (fun _ _ => rfl)]
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_one _
      rw [sum_add_distrib, hconst]
    _ = (b * c : ℕ) + ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin b × Fin c)).bipartiteBelow
              (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij) := by
      rw [sum_choose_card_Lset2_eq_sum_pairPlaces2]
    _ ≤ (b * c : ℕ) + #((univ : Finset (Fin a)).powersetCard 2) * M := by
      refine Nat.add_le_add_left ?_ _
      calc ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2, _
          ≤ ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, M := by
            refine sum_le_sum ?_
            intro ij hij; exact hbound ij hij
        _ = #((univ : Finset (Fin a)).powersetCard 2) * M := sum_const_nat (fun _ _ => rfl)
    _ = b * c + a.choose 2 * M := by
      have hchoose : #((univ : Finset (Fin a)).powersetCard 2) = a.choose 2 := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [hchoose]

section StageB

open Classical in
/-- The block with `a` layers from one table `T i j` per layer pair, for `b` rows and `c`
columns: a position of `T i j` is filled in the layers i and j, every other position only in
layer 0. -/
noncomputable def thick2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c)) :
    Finset (Fin a × Fin b × Fin c) :=
  Finset.univ.filter fun x =>
    (∃ i j, i < j ∧ x.2 ∈ T i j ∧ (x.1 = i ∨ x.1 = j)) ∨
      ((∀ i j, i < j → x.2 ∉ T i j) ∧ x.1.val = 0)

/-- A position that is filled in two layers i < j belongs to the table of this pair. -/
theorem mem_of_both2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin b × Fin c}
    (h1 : (i, p) ∈ thick2 T) (h2 : (j, p) ∈ thick2 T) : p ∈ T i j := by
  simp only [thick2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨k, l, hkl, hp, hk⟩ | ⟨hnb, hi0⟩
  · rcases h2 with ⟨k', l', hkl', hp', hk'⟩ | ⟨hnb', hj0⟩
    · by_cases hne : (k, l) = (k', l')
      · obtain ⟨rfl, rfl⟩ := Prod.mk_inj.mp hne
        have hkey : (i, j) = (k, l) := by
          rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
          · exact absurd hij (lt_irrefl _)
          · rfl
          · exact absurd (lt_of_lt_of_le hij (le_of_lt hkl)) (lt_irrefl _)
          · exact absurd hij (lt_irrefl _)
        obtain ⟨rfl, rfl⟩ := Prod.mk_inj.mp hkey
        exact hp
      · have hd : Disjoint (T k l) (T k' l') := hT k l k' l' hkl hkl' hne
        exact absurd hp' (Finset.disjoint_left.1 hd hp)
    · exact absurd hp (hnb' k l hkl)
  · rcases h2 with ⟨k', l', hkl', hp', hk'⟩ | ⟨hnb', hj0⟩
    · exact absurd hp' (hnb k' l' hkl')
    · have hij' : i = j := Fin.ext (by simp [hi0, hj0])
      rw [hij'] at hij
      exact absurd hij (lt_irrefl _)

/-- If all tables are free of rectangles and pairwise disjoint, the block has no box. -/
theorem thick_noBox2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree2 (T i j)) : ¬ HasBox3 (thick2 T) := by
  intro hbox
  rcases hbox with ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx, hy, hz, h11, h12, h21, h22, h31, h32, h33, h34⟩
  have m1 : (y₁, z₁) ∈ T x₁ x₂ := mem_of_both2 T hT hx h11 h31
  have m2 : (y₂, z₁) ∈ T x₁ x₂ := mem_of_both2 T hT hx h21 h33
  have m3 : (y₁, z₂) ∈ T x₁ x₂ := mem_of_both2 T hT hx h12 h32
  have m4 : (y₂, z₂) ∈ T x₁ x₂ := mem_of_both2 T hT hx h22 h34
  exact hR x₁ x₂ hx y₁ y₂ z₁ z₂ hy hz ⟨m1, m3, m2, m4⟩

/-- A position in one of the tables is filled in exactly two layers. -/
theorem layers_two2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin b × Fin c} (hp : p ∈ T i j) :
    ∀ k : Fin a, (k, p) ∈ thick2 T ↔ k = i ∨ k = j := by
  intro k
  simp only [thick2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    cases h with
    | inl e =>
      obtain ⟨i', j', hij', hp', hpos⟩ := e
      have heq : (i', j') = (i, j) := by
        by_contra hne
        have hd := hT i' j' i j hij' hij hne
        exact (Finset.disjoint_left.mp hd hp') hp
      cases heq
      exact hpos
    | inr h0 =>
      exact (h0.1 i j hij hp).elim
  · intro h
    exact Or.inl ⟨i, j, hij, hp, h⟩

/-- A position in no table is filled in layer 0 only. -/
theorem layers_one2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    {p : Fin b × Fin c} (hp : ∀ i j, i < j → p ∉ T i j) :
    ∀ k : Fin a, (k, p) ∈ thick2 T ↔ k.val = 0 := by
  intro k
  simp only [thick2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    cases h with
    | inl e =>
      obtain ⟨i', j', hij', hp', _⟩ := e
      exact ((hp i' j' hij') hp').elim
    | inr h0 =>
      exact h0.2
  · intro h
    exact Or.inr ⟨hp, h⟩

/-- (a) A position in one of the tables has exactly two filled layers. -/
theorem count_two2 {a b c : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    {i j : Fin a} (hij : i < j) {p : Fin b × Fin c} (hp : p ∈ T i j) :
    (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick2 T).card = 2 := by
  have H : Finset.univ.filter (fun k : Fin a => (k, p) ∈ thick2 T) = {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact (layers_two2 T hT hij hp k)
  rw [H]
  have hne : i ≠ j := by
    rintro rfl
    exact Fin.lt_irrefl _ hij
  exact Finset.card_pair hne

/-- (b) A position in no table has exactly one filled layer. -/
theorem count_one2 {a b c : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin b × Fin c))
    {p : Fin b × Fin c} (hp : ∀ i j, i < j → p ∉ T i j) :
    (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick2 T).card = 1 := by
  have H : Finset.univ.filter (fun k : Fin a => (k, p) ∈ thick2 T) = {⟨0, ha⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [layers_one2 T hp k, Fin.ext_iff]
  rw [H]
  exact Finset.card_singleton _

/-- (c) Count the cells of a block place by place. -/
theorem card_by_place2 {a b c : ℕ} (S : Finset (Fin a × Fin b × Fin c)) :
    S.card = ∑ p : Fin b × Fin c, (Finset.univ.filter fun k : Fin a => (k, p) ∈ S).card := by
  have hL : S.card = ∑ x : Fin a × Fin b × Fin c, if x ∈ S then 1 else 0 := by
    rw [show S = (Finset.univ : Finset (Fin a × Fin b × Fin c)).filter (fun x => x ∈ S) from (by ext x; simp),
        Finset.card_filter (fun x => x ∈ S) (Finset.univ : Finset (Fin a × Fin b × Fin c))]
    simp
  have hR : (∑ p : Fin b × Fin c, (Finset.univ.filter (fun k : Fin a => (k, p) ∈ S)).card) =
          (∑ p : Fin b × Fin c, ∑ k : Fin a, if (k, p) ∈ S then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_filter (fun k : Fin a => (k, p) ∈ S) (Finset.univ : Finset (Fin a))]
  rw [hL, hR]
  rw [Fintype.sum_prod_type (fun x : Fin a × Fin b × Fin c => if x ∈ S then 1 else 0)]
  rw [Finset.sum_comm]

/-- If the places in the tables count 2, all other places count 1, and every table has `m`
places, then the sum over all places is `b * c + a.choose 2 * m`. -/
theorem sum_counts2 {a b c m : ℕ} (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hm : ∀ i j, i < j → (T i j).card = m) (cnt : Fin b × Fin c → ℕ)
    (h2 : ∀ i j, i < j → ∀ p ∈ T i j, cnt p = 2)
    (h1 : ∀ p, (∀ i j, i < j → p ∉ T i j) → cnt p = 1) :
    ∑ p, cnt p = b * c + a.choose 2 * m := by
  classical
  let P : Finset (Fin a × Fin a) := Finset.univ.filter fun x => x.1 < x.2
  let U : Finset (Fin b × Fin c) := P.biUnion fun ij => T ij.1 ij.2
  have key : ∀ x ∈ P, x.1 < x.2 := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hPD : (P : Set (Fin a × Fin a)).PairwiseDisjoint (fun ij => T ij.1 ij.2) := by
    intro i hi j hj hij
    exact hT i.1 i.2 j.1 j.2 (key i hi) (key j hj) hij
  have hU : U.card = a.choose 2 * m := by
    have hUnfold : U = P.biUnion (fun ij => T ij.1 ij.2) := rfl
    rw [hUnfold, Finset.card_biUnion hPD]
    have hsum : ∑ u ∈ P, (T u.1 u.2).card = P.card * m := by
      have : ∀ u ∈ P, (T u.1 u.2).card = m := by
        intro u hu
        exact hm u.1 u.2 (key u hu)
      rw [Finset.sum_const_nat this]
    rw [hsum]
    have hPdef : P = (Finset.univ : Finset (Fin a × Fin a)).filter fun x => x.1 < x.2 := rfl
    rw [hPdef, pairs_card]
  have hc : ∀ p, cnt p = 1 + (if p ∈ U then 1 else 0) := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨ij, hij, hpT⟩ := Finset.mem_biUnion.mp hp
      have hcp : cnt p = 2 := h2 ij.1 ij.2 (key ij hij) p hpT
      rw [if_pos hp]
      omega
    · have hnot : ∀ i j, i < j → p ∉ T i j := by
        intro i j hij hpin
        exact hp (Finset.mem_biUnion.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hpin⟩)
      have hcp : cnt p = 1 := h1 p hnot
      rw [if_neg hp]
      omega
  have hsum1 : ∑ p : Fin b × Fin c, cnt p
      = ∑ p : Fin b × Fin c, (1 + (if p ∈ U then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro p _
    exact hc p
  rw [hsum1, Finset.sum_add_distrib]
  have hA : ∑ p : Fin b × Fin c, (1 : ℕ) = b * c := by
    rw [← Finset.card_eq_sum_ones, Finset.card_univ, Fintype.card_prod]
    simp only [Fintype.card_fin]
  have hB : ∑ p : Fin b × Fin c, (if p ∈ U then 1 else 0) = U.card := by
    rw [← Finset.card_filter]
    congr 1
    ext q
    simp
  rw [hA, hB, hU]

end StageB

/-- (b) Disjoint tables without rectangles, all with `m` places, give a block. -/
theorem block_of_tables {a b c m : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree2 (T i j)) (hm : ∀ i j, i < j → (T i j).card = m) :
    b * c + a.choose 2 * m ∈ Sizes3 a b c := by
  refine ⟨thick2 T, thick_noBox2 T hT hR, ?_⟩
  rw [card_by_place2]
  exact sum_counts2 T hT hm
    (fun p => (Finset.univ.filter fun k : Fin a => (k, p) ∈ thick2 T).card)
    (fun i j hij p hp => count_two2 T hT hij hp)
    (fun p hp => count_one2 ha T hp)

section StageC

/-- The double-counting bound: `Σ_p C(#(Lset2 S p), 2) ≤ a.choose 2 * M`. -/
lemma sum_choose_Lset_le2 {a b c M : ℕ}
    (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    ∑ p ∈ (univ : Finset (Fin b × Fin c)), Nat.choose #(Lset2 S p) 2
      ≤ a.choose 2 * M := by
  calc ∑ p ∈ (univ : Finset (Fin b × Fin c)), Nat.choose #(Lset2 S p) 2
      = ∑ ij ∈ (univ : Finset (Fin a)).powersetCard 2,
          #((univ : Finset (Fin b × Fin c)).bipartiteBelow
              (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) ij) :=
        sum_choose_card_Lset2_eq_sum_pairPlaces2 S
    _ ≤ ∑ _ij ∈ (univ : Finset (Fin a)).powersetCard 2, M := by
      refine sum_le_sum ?_
      intro ij hij
      rw [mem_powersetCard] at hij
      obtain ⟨_, hcard⟩ := hij
      obtain ⟨i, j, hinj, hijij⟩ := (card_eq_two).mp hcard
      subst hijij
      have heq : ((univ : Finset (Fin b × Fin c)).bipartiteBelow
            (fun (p : Fin b × Fin c) (ij : Finset (Fin a)) => ∀ k ∈ ij, (k, p.1, p.2) ∈ S) {i, j})
          = pairPlaces2 S i j := by
        ext p
        simp only [mem_bipartiteBelow, mem_univ, true_and, mem_pairPlaces2]
        constructor
        · intro h; exact ⟨h i (by simp), h j (by simp)⟩
        · rintro ⟨h1, h2⟩ k hk
          have : k = i ∨ k = j := by simpa using hk
          rcases this with rfl | rfl
          · exact h1
          · exact h2
      rw [heq]
      exact card_pairPlaces2_le hM hS hinj
    _ = a.choose 2 * M := by
      have hchoose : #((univ : Finset (Fin a)).powersetCard 2) = a.choose 2 := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      rw [sum_const_nat (fun _ _ => rfl), hchoose]

end StageC

/-- (c) A block that reaches the bound needs room for all the tables. -/
theorem room_of_block {a b c M : ℕ}
    (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    (h : b * c + a.choose 2 * M ∈ Sizes3 a b c) : a.choose 2 * M ≤ b * c := by
  obtain ⟨S, hSn, hSc⟩ := h
  -- Count filled layers place by place.
  set f := fun p => #(Lset2 S p) with hf_def
  have hsum : ∑ p, f p = Fintype.card (Fin b × Fin c) + a.choose 2 * M := by
    calc ∑ p, f p
        = ∑ p ∈ (univ : Finset (Fin b × Fin c)), #(Lset2 S p) := by rfl
      _ = #S := (card_eq_sum_card_Lset2 S).symm
      _ = b * c + a.choose 2 * M := hSc
      _ = Fintype.card (Fin b × Fin c) + a.choose 2 * M := by
        simp only [Fintype.card_prod, Fintype.card_fin]
  -- The sum of C(f(p),2) is at most the number of pairs times places per pair.
  have hsum2 : ∑ p, (f p).choose 2 ≤ a.choose 2 * M := by
    simpa using sum_choose_Lset_le2 hM S hSn
  -- By `le_card_of_sums`, the extra cells need at most `b * c` places.
  have hbound : a.choose 2 * M ≤ Fintype.card (Fin b × Fin c) :=
    le_card_of_sums f _ hsum hsum2
  simpa [Fintype.card_prod] using hbound

end PlaneBox
