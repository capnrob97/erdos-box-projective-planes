import PlaneBox.Rect

/-!
# The tables from points and lines
-/

namespace PlaneBox

namespace StripProof

/-- A table (rows R, columns C) has a rectangle if two rows have two common columns. -/
def RectFree {R C : Type} (P : Set (R × C)) : Prop :=
  ∀ r s c d, r ≠ s → c ≠ d → ¬ ((r, c) ∈ P ∧ (r, d) ∈ P ∧ (s, c) ∈ P ∧ (s, d) ∈ P)

variable {F : Type} [Field F]

/-- Table number k. Rows: the points (x, y) and one row for each direction (`none` = vertical).
Columns: the lines (direction, number). -/
def T (π : F → Option F → Option F) (k : F) : Set (((F × F) ⊕ Option F) × (Option F × F)) :=
  fun p => match p with
    | (Sum.inl (x, y), (some m, b)) => y = m * x + b + k
    | (Sum.inl (x, _), (none, z)) => x = z + k
    | (Sum.inr r, (c, _)) => c = π k r

/-- Different tables have no place in common. -/
theorem T_disjoint (π : F → Option F → Option F) (hπ : ∀ r k l, π k r = π l r → k = l)
    {k l : F} (hkl : k ≠ l) : Disjoint (T π k) (T π l) := by
  rw [Set.disjoint_left]
  rintro ⟨row, col⟩ hp1 hp2
  rcases row with (⟨x, y⟩ | r)
  · rcases col with ⟨mo, b⟩
    cases mo with
    | some m =>
      have h1 : y = m * x + b + k := hp1
      have h2 : y = m * x + b + l := hp2
      apply hkl
      calc k = y - m * x - b := by rw [h1]; ring
        _ = l := by rw [h2]; ring
    | none =>
      have h1 : x = b + k := hp1
      have h2 : x = b + l := hp2
      apply hkl
      calc k = x - b := by rw [h1]; ring
        _ = l := by rw [h2]; ring
  · rcases col with ⟨c, _⟩
    have h1 : c = π k r := hp1
    have h2 : c = π l r := hp2
    exact hkl (hπ r k l (h1.symm.trans h2))

/-- No table has a rectangle. -/
theorem T_rectFree (π : F → Option F → Option F) (hπ : ∀ k, Function.Injective (π k)) (k : F) :
    RectFree (T π k) := by
  intro r s c d hrs hcd
  rintro ⟨hrc, hrd, hsc, hsd⟩
  rcases r with (⟨x, y⟩ | u)
  · rcases s with (⟨x', y'⟩ | v)
    · -- both rows are points
      rcases c with ⟨co, cb⟩
      rcases d with ⟨do_, db⟩
      cases co with
      | some m =>
        cases do_ with
        | some m' =>
          have h1 : y = m * x + cb + k := hrc
          have h2 : y = m' * x + db + k := hrd
          have h3 : y' = m * x' + cb + k := hsc
          have h4 : y' = m' * x' + db + k := hsd
          have key : (m - m') * (x - x') = 0 :=
            calc (m - m') * (x - x')
                = (m * x + cb + k) - (m' * x + db + k)
                    - ((m * x' + cb + k) - (m' * x' + db + k)) := by ring
              _ = y - y - (y' - y') := by rw [← h1, ← h2, ← h3, ← h4]
              _ = 0 := by ring
          rcases mul_eq_zero.mp key with hm | hx
          · have hmm : m = m' := sub_eq_zero.mp hm
            rw [← hmm] at h2
            have hbd : cb = db := by
              have e : m * x + cb + k = m * x + db + k := h1.symm.trans h2
              linear_combination e
            exact hcd (by simp [hmm, hbd])
          · have hxx : x = x' := sub_eq_zero.mp hx
            have hyy : y = y' := by
              calc y = m * x + cb + k := h1
                _ = m * x' + cb + k := by rw [hxx]
                _ = y' := h3.symm
            exact hrs (by simp [hxx, hyy])
        | none =>
          have hxx : x = x' := by
            have a : x = db + k := hrd
            have b : x' = db + k := hsd
            exact a.trans b.symm
          have hyy : y = y' := by
            calc y = m * x + cb + k := hrc
              _ = m * x' + cb + k := by rw [hxx]
              _ = y' := hsc.symm
          exact hrs (by simp [hxx, hyy])
      | none =>
        cases do_ with
        | some m' =>
          have hxx : x = x' := by
            have a : x = cb + k := hrc
            have b : x' = cb + k := hsc
            exact a.trans b.symm
          have hyy : y = y' := by
            calc y = m' * x + db + k := hrd
              _ = m' * x' + db + k := by rw [hxx]
              _ = y' := hsd.symm
          exact hrs (by simp [hxx, hyy])
        | none =>
          have hzz : cb = db := by
            have e : cb + k = db + k := hrc.symm.trans hrd
            linear_combination e
          exact hcd (by simp [hzz])
    · -- r is a point, s is a direction row
      rcases c with ⟨co, cb⟩
      rcases d with ⟨do_, db⟩
      have hv1 : co = π k v := hsc
      have hv2 : do_ = π k v := hsd
      have hco : co = do_ := hv1.trans hv2.symm
      cases co with
      | some m =>
        rw [← hco] at hrd
        have hbd : cb = db := by
          have e : m * x + cb + k = m * x + db + k := hrc.symm.trans hrd
          linear_combination e
        exact hcd (by simp [hco, hbd])
      | none =>
        rw [← hco] at hrd
        have hzz : cb = db := by
          have e : cb + k = db + k := hrc.symm.trans hrd
          linear_combination e
        exact hcd (by simp [hco, hzz])
  · rcases s with (⟨x', y'⟩ | v)
    · -- r is a direction row, s is a point
      rcases c with ⟨co, cb⟩
      rcases d with ⟨do_, db⟩
      have hv1 : co = π k u := hrc
      have hv2 : do_ = π k u := hrd
      have hco : co = do_ := hv1.trans hv2.symm
      cases co with
      | some m =>
        rw [← hco] at hsd
        have hbd : cb = db := by
          have e : m * x' + cb + k = m * x' + db + k := hsc.symm.trans hsd
          linear_combination e
        exact hcd (by simp [hco, hbd])
      | none =>
        rw [← hco] at hsd
        have hzz : cb = db := by
          have e : cb + k = db + k := hsc.symm.trans hsd
          linear_combination e
        exact hcd (by simp [hco, hzz])
    · -- both rows are direction rows
      have a : c.1 = π k u := hrc
      have b : c.1 = π k v := hsc
      have huv : u = v := hπ k (a.symm.trans b)
      exact hrs (by simp [huv])

section Sizes

variable [Fintype F]

omit [Field F] in
/-- For each k a new order of the directions; two different k never agree in a place. -/
theorem exists_latin : ∃ π : F → Option F → Option F,
    (∀ r k l, π k r = π l r → k = l) ∧ ∀ k, Function.Injective (π k) := by
  classical
  have hc : Fintype.card (Option F) = Fintype.card (ZMod (Fintype.card F + 1)) := by
    rw [Fintype.card_option, ZMod.card]
  let e : Option F ≃ ZMod (Fintype.card F + 1) := Fintype.equivOfCardEq hc
  refine ⟨fun k r => e.symm (e r + e (some k)), ?_, ?_⟩
  · intro r k l h
    exact Option.some.inj (e.injective (add_left_cancel (e.symm.injective h)))
  · intro k r s h
    exact e.injective (add_right_cancel (e.symm.injective h))

omit [Field F] in
open Classical in
/-- If the rows with property P are exactly the values of an injective function g on `Option F`,
there are q + 1 of them. -/
theorem card_of_list {R : Type} [Fintype R] (P : R → Prop) (g : Option F → R)
    (hg : Function.Injective g) (hP : ∀ r, P r ↔ ∃ t, g t = r) :
    (Finset.univ.filter P).card = Fintype.card F + 1 := by
  have hFilter : Finset.univ.filter P = Finset.univ.image g := by
    ext r
    simp [hP]
  have hCard := Finset.card_image_of_injective (Finset.univ : Finset (Option F)) hg
  rw [hFilter, hCard, Finset.card_univ, Fintype.card_option]

/-- The rows of a column (some m, b): the points (x, m x + b + k) and one direction row r0. -/
def gSome (m b k : F) (r0 : Option F) : Option F → (F × F) ⊕ Option F
  | some x => Sum.inl (x, m * x + b + k)
  | none => Sum.inr r0

/-- The rows of a column (none, z): the points (z + k, y) and one direction row r0. -/
def gNone (z k : F) (r0 : Option F) : Option F → (F × F) ⊕ Option F
  | some y => Sum.inl (z + k, y)
  | none => Sum.inr r0

omit [Fintype F] in
theorem gSome_inj (m b k : F) (r0 : Option F) : Function.Injective (gSome m b k r0) := by
  intro s t h
  cases s
  case some x =>
    cases t
    case some y =>
      simp only [gSome] at h
      cases h
      rfl
    case none =>
      simp only [gSome] at h
      cases h
  case none =>
    cases t
    case some y =>
      simp only [gSome] at h
      cases h
    case none =>
      rfl

omit [Fintype F] in
theorem gNone_inj (z k : F) (r0 : Option F) : Function.Injective (gNone z k r0) := by
  intro s t h
  cases s
  case some y =>
    cases t
    case some y₁ =>
      simp only [gNone] at h
      cases h
      rfl
    case none =>
      simp only [gNone] at h
      cases h
  case none =>
    cases t
    case some y =>
      simp only [gNone] at h
      cases h
    case none =>
      rfl

/-- The rows of a column (some m, b), when π k r0 = some m. -/
theorem mem_some (π : F → Option F → Option F) (hπ : ∀ k, Function.Injective (π k)) (k m b : F)
    (r0 : Option F) (h0 : π k r0 = some m) (r : (F × F) ⊕ Option F) :
    (r, (some m, b)) ∈ T π k ↔ ∃ t, gSome m b k r0 t = r := by
  rcases r with (⟨x, y⟩ | r)
  case inl =>
    constructor
    · intro h
      unfold T at h
      refine ⟨some x, ?_⟩
      simp only [gSome]
      rw [h]
    · rintro ⟨t, ht⟩
      cases t
      case some x' =>
        simp only [gSome] at ht
        cases ht
        change (T π k) (Sum.inl (x, m * x + b + k), (some m, b))
        unfold T
        rfl
      case none =>
        simp only [gSome] at ht
        cases ht
  case inr =>
    constructor
    · intro h
      unfold T at h
      have hr : r = r0 := (hπ k) (h.symm.trans h0.symm)
      refine ⟨none, ?_⟩
      simp only [gSome, hr]
    · rintro ⟨t, ht⟩
      cases t
      case some x' =>
        simp only [gSome] at ht
        cases ht
      case none =>
        simp only [gSome] at ht
        cases ht
        change (T π k) (Sum.inr r0, (some m, b))
        unfold T
        exact h0.symm

/-- The rows of a column (none, z), when π k r0 = none. -/
theorem mem_none (π : F → Option F → Option F) (hπ : ∀ k, Function.Injective (π k)) (k z : F)
    (r0 : Option F) (h0 : π k r0 = none) (r : (F × F) ⊕ Option F) :
    (r, ((none : Option F), z)) ∈ T π k ↔ ∃ t, gNone z k r0 t = r := by
  rcases r with (⟨x, y⟩ | r)
  case inl =>
    constructor
    · intro h
      unfold T at h
      refine ⟨some y, ?_⟩
      simp only [gNone]
      rw [h]
    · rintro ⟨t, ht⟩
      cases t
      case some y' =>
        simp only [gNone] at ht
        cases ht
        change (T π k) (Sum.inl (z + k, y), (none, z))
        unfold T
        rfl
      case none =>
        simp only [gNone] at ht
        cases ht
  case inr =>
    constructor
    · intro h
      unfold T at h
      have hr : r = r0 := (hπ k) (h.symm.trans h0.symm)
      refine ⟨none, ?_⟩
      simp only [gNone, hr]
    · rintro ⟨t, ht⟩
      cases t
      case some y' =>
        simp only [gNone] at ht
        cases ht
      case none =>
        simp only [gNone] at ht
        cases ht
        change (T π k) (Sum.inr r0, (none, z))
        unfold T
        exact h0.symm

open Classical in
/-- Every column has exactly q + 1 places in table k. -/
theorem column_card (π : F → Option F → Option F) (hπ : ∀ k, Function.Injective (π k))
    (k : F) (col : Option F × F) :
    (Finset.univ.filter fun row => (row, col) ∈ T π k).card = Fintype.card F + 1 := by
  obtain ⟨d, b⟩ := col
  obtain ⟨r0, h0⟩ := Finite.surjective_of_injective (hπ k) d
  cases d
  case none =>
    have hP : ∀ row, (row, ((none : Option F), b)) ∈ T π k ↔ ∃ t, gNone b k r0 t = row :=
      fun row => mem_none π hπ k b r0 h0 row
    exact card_of_list _ _ (gNone_inj b k r0) hP
  case some m =>
    have hP : ∀ row, (row, (some m, b)) ∈ T π k ↔ ∃ t, gSome m b k r0 t = row :=
      fun row => mem_some π hπ k m b r0 h0 row
    exact card_of_list _ _ (gSome_inj m b k r0) hP

end Sizes

end StripProof

open StripProof in
/-- For a prime power `q` there are `q` tables with `q² + q + 1` rows and `q² + q` columns:
disjoint, without rectangles, each with `(q² + q)(q + 1)` places. -/
theorem strip_tables {q : ℕ} (hq : IsPrimePow q) :
    ∃ T : Fin q → Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)),
      (∀ k l, k ≠ l → Disjoint (T k) (T l)) ∧ (∀ k, RectFree2 (T k)) ∧
      ∀ k, (T k).card = (q ^ 2 + q) * (q + 1) := by
  classical
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff q).mp hq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (GaloisField p m) := Fintype.ofFinite _
  -- The field: GaloisField p m has exactly q elements.
  have hfc : Fintype.card (GaloisField p m) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m (ne_of_gt hm), hpm]
  -- Bijections onto the index types of the rows, columns and tables.
  have hR : Fintype.card ((GaloisField p m × GaloisField p m) ⊕ Option (GaloisField p m))
      = q ^ 2 + q + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
        Fintype.card_fin, hfc]
    ring
  let eR : (GaloisField p m × GaloisField p m) ⊕ Option (GaloisField p m)
      ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hR
  have hC : Fintype.card (Option (GaloisField p m) × GaloisField p m) = q ^ 2 + q := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, hfc]
    ring
  let eC : Option (GaloisField p m) × GaloisField p m ≃ Fin (q ^ 2 + q) :=
    Fintype.equivFinOfCardEq hC
  let eF : GaloisField p m ≃ Fin q := Fintype.equivFinOfCardEq hfc
  let KK : Fin q → GaloisField p m := eF.symm
  -- Floyd's tables, indexed by KK k.
  obtain ⟨π, hlin, hinj⟩ := exists_latin (F := GaloisField p m)
  -- fib k col = the places of table KK k lying in column col.
  let fib : (k : Fin q) → Option (GaloisField p m) × GaloisField p m →
      Finset ((GaloisField p m × GaloisField p m) ⊕ Option (GaloisField p m)) :=
    fun k col => Finset.univ.filter (fun row => (row, col) ∈ T π (KK k))
  let emb : (k : Fin q) →
      (Σ col : Option (GaloisField p m) × GaloisField p m,
        (GaloisField p m × GaloisField p m) ⊕ Option (GaloisField p m)) →
      Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q) :=
    fun k z => (eR z.2, eC z.1)
  let mkS : Fin q → Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)) :=
    fun k => (Finset.univ.sigma (fib k)).image (emb k)
  -- Membership in S k is membership in Floyd's place set.
  have mem_sk : ∀ (k : Fin q) (x : Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)),
      x ∈ mkS k ↔ (eR.symm x.1, eC.symm x.2) ∈ T π (KK k) := by
    intro k x
    constructor
    · intro hx
      obtain ⟨z, hz, hxe⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hz2⟩ := Finset.mem_sigma.mp hz
      obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hz2
      have e1 : eR.symm x.1 = z.2 := by
        rw [← congrArg Prod.fst hxe, eR.symm_apply_apply]
      have e2 : eC.symm x.2 = z.1 := by
        rw [← congrArg Prod.snd hxe, eC.symm_apply_apply]
      rw [e1, e2]
      exact hmem
    · intro h
      refine Finset.mem_image.mpr ⟨⟨eC.symm x.2, eR.symm x.1⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact h
      · show (eR (eR.symm x.1), eC (eC.symm x.2)) = x
        rw [eR.apply_symm_apply, eC.apply_symm_apply]
  -- Each fiber has q + 1 places (Floyd's column_card).
  have hfib : ∀ (k : Fin q) (col : Option (GaloisField p m) × GaloisField p m),
      (fib k col).card = q + 1 := by
    intro k col
    have e : fib k col = Finset.univ.filter (fun row => (row, col) ∈ T π (KK k)) := rfl
    rw [e, column_card π hinj (KK k) col, hfc]
  -- emb k is injective.
  have himb : ∀ (k : Fin q), Function.Injective (emb k) := by
    intro k a b hab
    rcases a with ⟨ca, ra⟩
    rcases b with ⟨cb, rb⟩
    have hab' : (eR ra, eC ca) = (eR rb, eC cb) := hab
    have h1 : eR ra = eR rb := congrArg Prod.fst hab'
    have h2 : eC ca = eC cb := congrArg Prod.snd hab'
    have hca : ca = cb := eC.injective h2
    have hra : ra = rb := eR.injective h1
    rw [hca, hra]
  refine ⟨mkS, ?_, ?_, ?_⟩
  · -- Disjointness across tables.
    intro k l hkl
    have hne : KK k ≠ KK l := by
      intro h
      apply hkl
      calc k = eF (KK k) := (Equiv.apply_symm_apply eF k).symm
           _ = eF (KK l) := congrArg eF h
           _ = l := Equiv.apply_symm_apply eF l
    rw [Finset.disjoint_left]
    intro x hxk hxl
    have h1 := (mem_sk k x).mp hxk
    have h2 := (mem_sk l x).mp hxl
    exact Set.disjoint_left.mp (T_disjoint π hlin hne) h1 h2
  · -- No rectangle in any table.
    intro k x₁ x₂ y₁ y₂ hltx hltys hfour
    obtain ⟨h11, h12, h21, h22⟩ := hfour
    have hne1 : eR.symm x₁ ≠ eR.symm x₂ := fun h => ne_of_lt hltx (by simpa using congrArg eR h)
    have hne2 : eC.symm y₁ ≠ eC.symm y₂ := fun h => ne_of_lt hltys (by simpa using congrArg eC h)
    have m1 := (mem_sk k (x₁, y₁)).mp h11
    have m12 := (mem_sk k (x₁, y₂)).mp h12
    have m21 := (mem_sk k (x₂, y₁)).mp h21
    have m22 := (mem_sk k (x₂, y₂)).mp h22
    exact T_rectFree π hinj (KK k) (eR.symm x₁) (eR.symm x₂) (eC.symm y₁) (eC.symm y₂)
      hne1 hne2 ⟨m1, m12, m21, m22⟩
  · -- Size: q + 1 places in every column.
    intro k
    calc (mkS k).card
        = (Finset.univ.sigma (fib k)).card := by
          show ((Finset.univ.sigma (fib k)).image (emb k)).card = _
          exact Finset.card_image_of_injective _ (himb k)
    _ = ∑ col ∈ Finset.univ, (fib k col).card := by rw [Finset.card_sigma]
    _ = ∑ col ∈ Finset.univ, (q + 1) := Finset.sum_congr rfl fun col _ => hfib k col
    _ = (q ^ 2 + q) * (q + 1) := by
        rw [Finset.sum_const, Finset.card_univ]
        rw [show Fintype.card (Option (GaloisField p m) × GaloisField p m) = (q + 1) * q by
          simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hfc]]
        rw [Nat.nsmul_eq_mul]
        ring

end PlaneBox
