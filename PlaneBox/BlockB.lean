import Mathlib
import PlaneBox.Defs

/-! # Part (b): the construction `exists_block` -/

namespace PlaneBox

open Finset

variable {n : ℕ} [NeZero n]

/-- The difference of a place, as an element of `ZMod n`. -/
def d3 (y z : Fin n) : ZMod n := (z.val : ZMod n) - (y.val : ZMod n)

/-- Casting Fin values into `ZMod n` is injective. -/
lemma zmod_cast_fin_inj {n : ℕ} [NeZero n] (a b : Fin n) :
    ((a.val : ZMod n) = (b.val : ZMod n)) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hv
    exact Fin.ext hv
  · rintro rfl; rfl

/-- Four corners of a rectangle can never all have their differences in one
`DistinctDiffs` set. -/
lemma rect_contra (D : Finset (ZMod n)) (hD : DistinctDiffs D)
    (y₁ y₂ z₁ z₂ : Fin n) (hy12 : y₁ ≠ y₂) (hz12 : z₁ ≠ z₂)
    (h11 : d3 y₁ z₁ ∈ D) (h12 : d3 y₁ z₂ ∈ D)
    (h21 : d3 y₂ z₁ ∈ D) (h22 : d3 y₂ z₂ ∈ D) : False := by
  -- Key identity: both sides equal `↑z₂ - ↑z₁`.
  have hid : d3 y₁ z₂ - d3 y₁ z₁ = d3 y₂ z₂ - d3 y₂ z₁ := by
    simp only [d3]
    ring_nf
  have h := hD _ h12 _ h11 _ h22 _ h21 hid
  rcases h with h | ⟨hac, hbd⟩
  · -- `d3 y₁ z₂ = d3 y₁ z₁` forces `z₂ = z₁`.
    exfalso; apply hz12
    simp only [d3] at h
    have h' : (z₂.val : ZMod n) = (z₁.val : ZMod n) := by
      linear_combination h + (y₁.val : ZMod n)
    have hv := congrArg ZMod.val h'
    simp only [ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt z₂.isLt, Nat.mod_eq_of_lt z₁.isLt] at hv
    exact Fin.ext hv.symm
  · -- `d3 y₁ z₂ = d3 y₂ z₂` forces `y₁ = y₂`.
    exfalso; apply hy12
    simp only [d3] at hac
    have h' : (y₁.val : ZMod n) = (y₂.val : ZMod n) := by
      linear_combination -hac + (z₂.val : ZMod n)
    have hv := congrArg ZMod.val h'
    simp only [ZMod.val_natCast] at hv
    rw [Nat.mod_eq_of_lt y₁.isLt, Nat.mod_eq_of_lt y₂.isLt] at hv
    exact Fin.ext hv

/-- The block built from three disjoint difference sets. Over a place with
difference `d = z - y`: if `d ∈ A`, layers 0 and 1 are filled; if `d ∈ B`,
layers 0 and 2; if `d ∈ C`, layers 1 and 2; otherwise only layer 0.
One filter on all cells. -/
def blockFromSets (A B C : Finset (ZMod n)) : Finset (Fin 3 × Fin n × Fin n) :=
  (univ : Finset (Fin 3 × Fin n × Fin n)).filter fun x =>
    if x.1.val = 0 then ¬ d3 x.2.1 x.2.2 ∈ C
    else if x.1.val = 1 then d3 x.2.1 x.2.2 ∈ A ∨ d3 x.2.1 x.2.2 ∈ C
    else d3 x.2.1 x.2.2 ∈ B ∨ d3 x.2.1 x.2.2 ∈ C

@[simp] lemma mem_blockFromSets {A B C : Finset (ZMod n)} {x : Fin 3 × Fin n × Fin n} :
    x ∈ blockFromSets A B C ↔
      if x.1.val = 0 then ¬ d3 x.2.1 x.2.2 ∈ C
      else if x.1.val = 1 then d3 x.2.1 x.2.2 ∈ A ∨ d3 x.2.1 x.2.2 ∈ C
      else d3 x.2.1 x.2.2 ∈ B ∨ d3 x.2.1 x.2.2 ∈ C := by
  simp only [blockFromSets, mem_filter, mem_univ, true_and]

/-- Layer-wise unfolding of `mem_blockFromSets`. -/
lemma block_layer0 (A B C : Finset (ZMod n)) (y z : Fin n) :
    ((⟨0, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C ↔
      ¬ d3 y z ∈ C := by
  simp [mem_blockFromSets]

lemma block_layer1 (A B C : Finset (ZMod n)) (y z : Fin n) :
    ((⟨1, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C ↔
      d3 y z ∈ A ∨ d3 y z ∈ C := by
  have h0 : ¬((⟨1, by decide⟩ : Fin 3).val = 0) := by decide
  simp [mem_blockFromSets, h0]

lemma block_layer2 (A B C : Finset (ZMod n)) (y z : Fin n) :
    ((⟨2, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C ↔
      d3 y z ∈ B ∨ d3 y z ∈ C := by
  have h0 : ¬((⟨2, by decide⟩ : Fin 3).val = 0) := by decide
  have h1 : ¬((⟨2, by decide⟩ : Fin 3).val = 1) := by decide
  simp [mem_blockFromSets, h0, h1]

/-- The inverse map of `z ↦ d3 y z`, from differences back to places. -/
def invD3 (y : Fin n) : ZMod n → Fin n := fun t =>
  ⟨(t + (y.val : ZMod n)).val, ZMod.val_lt _⟩

lemma d3_invD3 (y : Fin n) (t : ZMod n) : d3 y (invD3 y t) = t := by
  show ((⟨(t + (y.val : ZMod n)).val, ZMod.val_lt _⟩ : Fin n).val : ZMod n)
    - (y.val : ZMod n) = t
  rw [ZMod.natCast_zmod_val]
  abel

lemma invD3_injective (y : Fin n) : Function.Injective (invD3 y) := by
  intro t₁ t₂ h
  have hv : (t₁ + (y.val : ZMod n)).val = (t₂ + (y.val : ZMod n)).val :=
    Fin.ext_iff.mp h
  have hc : ((t₁ + (y.val : ZMod n)).val : ZMod n)
      = ((t₂ + (y.val : ZMod n)).val : ZMod n) :=
    congrArg Nat.cast hv
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hc
  exact add_right_cancel hc

/-- For a fixed `y`, the places whose difference lies in `D` have exactly `#D`
many `z`: the map `z ↦ d3 y z` is a bijection `Fin n ≃ ZMod n`. -/
lemma card_z_filter (D : Finset (ZMod n)) (y : Fin n) :
    #((univ : Finset (Fin n)).filter (fun z => d3 y z ∈ D)) = #D := by
  have himage : (univ : Finset (Fin n)).filter (fun z => d3 y z ∈ D)
      = D.image (invD3 y) := by
    ext z
    simp only [mem_filter]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨_, hzD⟩
      refine ⟨d3 y z, hzD, ?_⟩
      have hv : ((z.val : ℕ) : ZMod n) = d3 y z + (y.val : ZMod n) := by
        simp only [d3]; abel
      have hw : ((invD3 y (d3 y z)).val : ZMod n) = d3 y z + (y.val : ZMod n) :=
        ZMod.natCast_zmod_val _
      have hcast : ((z.val : ℕ) : ZMod n) = ((invD3 y (d3 y z)).val : ZMod n) := by
        rw [hv, hw]
      have hzmod : z.val % n = (invD3 y (d3 y z)).val % n := by
        have := congrArg ZMod.val hcast
        simpa only [ZMod.val_natCast] using this
      rw [Nat.mod_eq_of_lt z.isLt,
        Nat.mod_eq_of_lt (invD3 y (d3 y z)).isLt] at hzmod
      exact Fin.ext hzmod.symm
    · rintro ⟨t, htD, heq⟩
      subst heq
      simp only [d3_invD3]
      exact ⟨mem_univ _, htD⟩
  rw [himage, card_image_of_injOn]
  exact invD3_injective y |>.injOn

/-- The three layer pairs of two distinct layers of `Fin 3`. -/
lemma fin3_layer_cases (x₁ x₂ : Fin 3) (hx : x₁ < x₂) :
    ((x₁.val = 0 ∧ x₂.val = 1) ∨ (x₁.val = 0 ∧ x₂.val = 2)
      ∨ (x₁.val = 1 ∧ x₂.val = 2)) := by
  have hlt : x₁.val < x₂.val := Fin.lt_def.mp hx
  omega

/-- A box in the block would give four corners whose differences lie in one
`DistinctDiffs` set, because the sets are pairwise disjoint. -/
lemma noBox_blockFromSets (A B C : Finset (ZMod n))
    (hA : DistinctDiffs A) (hB : DistinctDiffs B) (hC : DistinctDiffs C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ¬ HasBox3 (blockFromSets A B C) := by
  rintro ⟨x₁, x₂, y₁, y₂, z₁, z₂, hx12, hy12, hz12, hc11, hc12, hc21, hc22,
    hd11, hd12, hd21, hd22⟩
  have hy := hy12.ne
  have hz := hz12.ne
  rcases fin3_layer_cases x₁ x₂ hx12 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · -- layers {0, 1}: layer-1 cells give `d ∈ A ∨ C`, layer-0 cells give
    -- `d ∉ C`; disjointness leaves only `A`.
    have e₁ : x₁ = (⟨0, by decide⟩ : Fin 3) := Fin.ext h0
    have e₂ : x₂ = (⟨1, by decide⟩ : Fin 3) := Fin.ext h1
    subst e₁; subst e₂
    have m : ∀ y z : Fin n,
        ((⟨1, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C →
        ((⟨0, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C → d3 y z ∈ A := by
      intro y z h1 h2
      rcases (block_layer1 A B C y z).mp h1 with h | h
      · exact h
      · exfalso
        exact (block_layer0 A B C y z).mp h2 h
    exact rect_contra A hA y₁ y₂ z₁ z₂ hy hz
      (m y₁ z₁ hd11 hc11) (m y₁ z₂ hd12 hc12)
      (m y₂ z₁ hd21 hc21) (m y₂ z₂ hd22 hc22)
  · -- layers {0, 2}: likewise all four differences lie in `B`.
    have e₁ : x₁ = (⟨0, by decide⟩ : Fin 3) := Fin.ext h0
    have e₂ : x₂ = (⟨2, by decide⟩ : Fin 3) := Fin.ext h1
    subst e₁; subst e₂
    have m : ∀ y z : Fin n,
        ((⟨2, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C →
        ((⟨0, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C → d3 y z ∈ B := by
      intro y z h1 h2
      rcases (block_layer2 A B C y z).mp h1 with h | h
      · exact h
      · exfalso
        exact (block_layer0 A B C y z).mp h2 h
    exact rect_contra B hB y₁ y₂ z₁ z₂ hy hz
      (m y₁ z₁ hd11 hc11) (m y₁ z₂ hd12 hc12)
      (m y₂ z₁ hd21 hc21) (m y₂ z₂ hd22 hc22)
  · -- layers {1, 2}: `(d ∈ A ∨ d ∈ C) ∧ (d ∈ B ∨ d ∈ C)` with pairwise
    -- disjointness forces `d ∈ C` at every corner.
    have e₁ : x₁ = (⟨1, by decide⟩ : Fin 3) := Fin.ext h0
    have e₂ : x₂ = (⟨2, by decide⟩ : Fin 3) := Fin.ext h1
    subst e₁; subst e₂
    have m : ∀ y z : Fin n,
        ((⟨1, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C →
        ((⟨2, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C → d3 y z ∈ C := by
      intro y z h1 h2
      rcases (block_layer1 A B C y z).mp h1 with h | h
      · rcases (block_layer2 A B C y z).mp h2 with h' | h'
        · exfalso; exact disjoint_left.mp hAB h h'
        · exfalso; exact disjoint_left.mp hAC h h'
      · exact h
    exact rect_contra C hC y₁ y₂ z₁ z₂ hy hz
      (m y₁ z₁ hc11 hd11) (m y₁ z₂ hc12 hd12)
      (m y₂ z₁ hc21 hd21) (m y₂ z₂ hc22 hd22)

-- Layer fibers as finsets of places (Sigma-typed over the first coordinate).
def fiber0 (A B C : Finset (ZMod n)) : Finset (Σ _ : Fin n, Fin n) :=
  Finset.sigma (univ : Finset (Fin n)) fun y =>
    (univ : Finset (Fin n)).filter fun z => ¬ d3 y z ∈ C

def fiber1 (A B C : Finset (ZMod n)) : Finset (Σ _ : Fin n, Fin n) :=
  Finset.sigma (univ : Finset (Fin n)) fun y =>
    (univ : Finset (Fin n)).filter fun z => d3 y z ∈ A ∨ d3 y z ∈ C

def fiber2 (A B C : Finset (ZMod n)) : Finset (Σ _ : Fin n, Fin n) :=
  Finset.sigma (univ : Finset (Fin n)) fun y =>
    (univ : Finset (Fin n)).filter fun z => d3 y z ∈ B ∨ d3 y z ∈ C

lemma card_fiber0 (A B C : Finset (ZMod n)) :
    #(fiber0 A B C) = n * (n - C.card) := by
  have hsum : ∀ y : Fin n,
      #((univ : Finset (Fin n)).filter fun z => ¬ d3 y z ∈ C) = n - C.card := by
    intro y
    have hf := card_filter_add_card_filter_not (fun z => d3 y z ∈ C)
      (s := (univ : Finset (Fin n)))
    rw [card_z_filter] at hf
    simp only [card_univ, Fintype.card_fin] at hf
    omega
  calc #(fiber0 A B C)
      = ∑ y ∈ (univ : Finset (Fin n)),
          #((univ : Finset (Fin n)).filter fun z => ¬ d3 y z ∈ C) := by
        simp only [fiber0, card_sigma]
      _ = ∑ y ∈ (univ : Finset (Fin n)), (n - C.card) := by
        refine sum_congr rfl ?_
        intro y _; exact hsum y
      _ = n * (n - C.card) := by rw [sum_const, card_univ, Fintype.card_fin]; simp

lemma card_fiber1 (A B C : Finset (ZMod n)) (hAC : Disjoint A C) :
    #(fiber1 A B C) = n * (A.card + C.card) := by
  have hsum : ∀ y : Fin n,
      #((univ : Finset (Fin n)).filter fun z => d3 y z ∈ A ∨ d3 y z ∈ C)
        = A.card + C.card := by
    intro y
    have heq : ((univ : Finset (Fin n)).filter
          (fun z => d3 y z ∈ A ∨ d3 y z ∈ C))
        = ((univ : Finset (Fin n)).filter fun z => d3 y z ∈ A)
            ∪ ((univ : Finset (Fin n)).filter fun z => d3 y z ∈ C) := by
      congr 1; ext z
      simp only [mem_filter, mem_union]; tauto
    rw [heq, card_union_of_disjoint]
    · rw [card_z_filter, card_z_filter]
    · rw [Finset.disjoint_filter]
      intro z _ hzA hzC
      exact (Finset.disjoint_left.mp hAC) hzA hzC
  calc #(fiber1 A B C)
      = ∑ y ∈ (univ : Finset (Fin n)),
          #((univ : Finset (Fin n)).filter fun z => d3 y z ∈ A ∨ d3 y z ∈ C) := by
        simp only [fiber1, card_sigma]
      _ = ∑ y ∈ (univ : Finset (Fin n)), (A.card + C.card) := by
        refine sum_congr rfl ?_
        intro y _; exact hsum y
      _ = n * (A.card + C.card) := by rw [sum_const, card_univ, Fintype.card_fin]; simp

lemma card_fiber2 (A B C : Finset (ZMod n)) (hBC : Disjoint B C) :
    #(fiber2 A B C) = n * (B.card + C.card) := by
  have hsum : ∀ y : Fin n,
      #((univ : Finset (Fin n)).filter fun z => d3 y z ∈ B ∨ d3 y z ∈ C)
        = B.card + C.card := by
    intro y
    have heq : ((univ : Finset (Fin n)).filter
          (fun z => d3 y z ∈ B ∨ d3 y z ∈ C))
        = ((univ : Finset (Fin n)).filter fun z => d3 y z ∈ B)
            ∪ ((univ : Finset (Fin n)).filter fun z => d3 y z ∈ C) := by
      congr 1; ext z
      simp only [mem_filter, mem_union]; tauto
    rw [heq, card_union_of_disjoint]
    · rw [card_z_filter, card_z_filter]
    · rw [Finset.disjoint_filter]
      intro z _ hzA hzC
      exact (Finset.disjoint_left.mp hBC) hzA hzC
  calc #(fiber2 A B C)
      = ∑ y ∈ (univ : Finset (Fin n)),
          #((univ : Finset (Fin n)).filter fun z => d3 y z ∈ B ∨ d3 y z ∈ C) := by
        simp only [fiber2, card_sigma]
      _ = ∑ y ∈ (univ : Finset (Fin n)), (B.card + C.card) := by
        refine sum_congr rfl ?_
        intro y _; exact hsum y
      _ = n * (B.card + C.card) := by rw [sum_const, card_univ, Fintype.card_fin]; simp

-- Layer filters of the block and their disjointness.
def layerCells0 (A B C : Finset (ZMod n)) :
    Finset (Fin 3 × Fin n × Fin n) :=
  (blockFromSets A B C).filter fun x => x.1.val = 0

def layerCells1 (A B C : Finset (ZMod n)) :
    Finset (Fin 3 × Fin n × Fin n) :=
  (blockFromSets A B C).filter fun x => x.1.val = 1

def layerCells2 (A B C : Finset (ZMod n)) :
    Finset (Fin 3 × Fin n × Fin n) :=
  (blockFromSets A B C).filter fun x => x.1.val = 2

lemma disjoint_layer01 (A B C : Finset (ZMod n)) :
    Disjoint (layerCells0 A B C) (layerCells1 A B C) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_filter, layerCells0, layerCells1] at hx₁ hx₂
  omega

lemma disjoint_layer02 (A B C : Finset (ZMod n)) :
    Disjoint (layerCells0 A B C) (layerCells2 A B C) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_filter, layerCells0, layerCells2] at hx₁ hx₂
  omega

lemma disjoint_layer12 (A B C : Finset (ZMod n)) :
    Disjoint (layerCells1 A B C) (layerCells2 A B C) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_filter, layerCells1, layerCells2] at hx₁ hx₂
  omega

lemma union_layers_eq_block (A B C : Finset (ZMod n)) :
    layerCells0 A B C ∪ (layerCells1 A B C ∪ layerCells2 A B C) =
      blockFromSets A B C := by
  ext x
  constructor
  · intro hx
    have hx' : x ∈ layerCells0 A B C ∨ x ∈ layerCells1 A B C ∨ x ∈ layerCells2 A B C := by
      simpa [mem_union] using hx
    rcases hx' with h | h | h <;> exact (Finset.mem_filter.mp h).1
  · intro hx
    have hv : x.1.val = 0 ∨ x.1.val = 1 ∨ x.1.val = 2 := by
      have := x.1.isLt
      omega
    have hmem : x ∈ layerCells0 A B C ∨ x ∈ layerCells1 A B C ∨ x ∈ layerCells2 A B C := by
      rcases hv with e | e | e
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, e⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hx, e⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hx, e⟩))
    simpa [mem_union] using hmem

lemma card_layer0_eq_fiber0 (A B C : Finset (ZMod n)) :
    #(layerCells0 A B C) = #(fiber0 A B C) := by
  apply Finset.card_bij (fun x _ => ⟨x.2.1, x.2.2⟩)
  · intro x hx
    have hxb : x ∈ blockFromSets A B C := (Finset.mem_filter.mp hx).1
    have hv : x.1.val = 0 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ea : a = (⟨0, by decide⟩ : Fin 3) := Fin.ext hv
      subst ea
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show ¬((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∈ C from
            (block_layer0 A B C p.1 p.2).mp hxb⟩⟩
  · intro x hx y hy h
    have hx0 : x.1.val = 0 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ha : a = (⟨0, by decide⟩ : Fin 3) := Fin.ext hx0
      subst ha
      rcases y with ⟨b, q⟩
      have hb : b = (⟨0, by decide⟩ : Fin 3) :=
        Fin.ext ((Finset.mem_filter.mp hy).2)
      subst hb
      have e1 : p.1 = q.1 := congrArg Sigma.fst h
      have e2 : p.2 = q.2 :=
        Fin.val_injective (congrArg (fun w => (w.2 : Fin n).val) h)
      exact Prod.ext rfl (Prod.ext e1 e2)
  · intro s hs
    obtain ⟨y, z⟩ := s
    have hs' : (Sigma.mk y z : Σ _ : Fin n, Fin n) ∈ fiber0 A B C := hs
    simp only [fiber0, Finset.mem_sigma] at hs'
    obtain ⟨hy, hz⟩ := hs'
    obtain ⟨hz', hd⟩ := Finset.mem_filter.mp hz
    have hmem : d3 y z ∉ C := by simpa using hd
    have hcell : ((⟨0, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C :=
      (block_layer0 A B C y z).mpr hmem
    refine ⟨(⟨0, by decide⟩, y, z), Finset.mem_filter.mpr ⟨hcell, rfl⟩, ?_⟩
    rfl

lemma card_layer1_eq_fiber1 (A B C : Finset (ZMod n)) :
    #(layerCells1 A B C) = #(fiber1 A B C) := by
  apply Finset.card_bij (fun x _ => ⟨x.2.1, x.2.2⟩)
  · intro x hx
    have hxb : x ∈ blockFromSets A B C := (Finset.mem_filter.mp hx).1
    have hv : x.1.val = 1 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ea : a = (⟨1, by decide⟩ : Fin 3) := Fin.ext hv
      subst ea
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∈ A ∨
              ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∈ C from
            (block_layer1 A B C p.1 p.2).mp hxb⟩⟩
  · intro x hx y hy h
    have hx0 : x.1.val = 1 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ha : a = (⟨1, by decide⟩ : Fin 3) := Fin.ext hx0
      subst ha
      rcases y with ⟨b, q⟩
      have hb : b = (⟨1, by decide⟩ : Fin 3) :=
        Fin.ext ((Finset.mem_filter.mp hy).2)
      subst hb
      have e1 : p.1 = q.1 := congrArg Sigma.fst h
      have e2 : p.2 = q.2 :=
        Fin.val_injective (congrArg (fun w => (w.2 : Fin n).val) h)
      exact Prod.ext rfl (Prod.ext e1 e2)
  · intro s hs
    obtain ⟨y, z⟩ := s
    have hs' : (Sigma.mk y z : Σ _ : Fin n, Fin n) ∈ fiber1 A B C := hs
    simp only [fiber1, Finset.mem_sigma] at hs'
    obtain ⟨hy, hz⟩ := hs'
    obtain ⟨hz', hd⟩ := Finset.mem_filter.mp hz
    have hmem : d3 y z ∈ A ∨ d3 y z ∈ C := by simpa using hd
    have hcell : ((⟨1, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C :=
      (block_layer1 A B C y z).mpr hmem
    refine ⟨(⟨1, by decide⟩, y, z), Finset.mem_filter.mpr ⟨hcell, rfl⟩, ?_⟩
    rfl

lemma card_layer2_eq_fiber2 (A B C : Finset (ZMod n)) :
    #(layerCells2 A B C) = #(fiber2 A B C) := by
  apply Finset.card_bij (fun x _ => ⟨x.2.1, x.2.2⟩)
  · intro x hx
    have hxb : x ∈ blockFromSets A B C := (Finset.mem_filter.mp hx).1
    have hv : x.1.val = 2 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ea : a = (⟨2, by decide⟩ : Fin 3) := Fin.ext hv
      subst ea
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∈ B ∨
              ((p.2.val : ZMod n) - (p.1.val : ZMod n)) ∈ C from
            (block_layer2 A B C p.1 p.2).mp hxb⟩⟩
  · intro x hx y hy h
    have hx0 : x.1.val = 2 := (Finset.mem_filter.mp hx).2
    cases x with
    | mk a p =>
      have ha : a = (⟨2, by decide⟩ : Fin 3) := Fin.ext hx0
      subst ha
      rcases y with ⟨b, q⟩
      have hb : b = (⟨2, by decide⟩ : Fin 3) :=
        Fin.ext ((Finset.mem_filter.mp hy).2)
      subst hb
      have e1 : p.1 = q.1 := congrArg Sigma.fst h
      have e2 : p.2 = q.2 :=
        Fin.val_injective (congrArg (fun w => (w.2 : Fin n).val) h)
      exact Prod.ext rfl (Prod.ext e1 e2)
  · intro s hs
    obtain ⟨y, z⟩ := s
    have hs' : (Sigma.mk y z : Σ _ : Fin n, Fin n) ∈ fiber2 A B C := hs
    simp only [fiber2, Finset.mem_sigma] at hs'
    obtain ⟨hy, hz⟩ := hs'
    obtain ⟨hz', hd⟩ := Finset.mem_filter.mp hz
    have hmem : d3 y z ∈ B ∨ d3 y z ∈ C := by simpa using hd
    have hcell : ((⟨2, by decide⟩ : Fin 3), y, z) ∈ blockFromSets A B C :=
      (block_layer2 A B C y z).mpr hmem
    refine ⟨(⟨2, by decide⟩, y, z), Finset.mem_filter.mpr ⟨hcell, rfl⟩, ?_⟩
    rfl

theorem exists_block {n : ℕ} [NeZero n] (A B C : Finset (ZMod n))
  (hA : DistinctDiffs A) (hB : DistinctDiffs B) (hC : DistinctDiffs C)
  (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
  n ^ 2 + n * (A.card + B.card + C.card) ∈ Sizes3 3 n n := by
  refine ⟨blockFromSets A B C, noBox_blockFromSets A B C hA hB hC hAB hAC hBC, ?_⟩
  have e : blockFromSets A B C
      = layerCells0 A B C ∪ (layerCells1 A B C ∪ layerCells2 A B C) :=
    (union_layers_eq_block A B C).symm
  rw [e]
  have h01 : Disjoint (layerCells0 A B C) (layerCells1 A B C ∪ layerCells2 A B C) := by
    rw [Finset.disjoint_union_right]
    exact ⟨disjoint_layer01 A B C, disjoint_layer02 A B C⟩
  have h12 : Disjoint (layerCells1 A B C) (layerCells2 A B C) :=
    disjoint_layer12 A B C
  rw [Finset.card_union_of_disjoint h01, Finset.card_union_of_disjoint h12]
  rw [card_layer0_eq_fiber0, card_layer1_eq_fiber1, card_layer2_eq_fiber2,
      card_fiber0, card_fiber1 A B C hAC, card_fiber2 A B C hBC]
  have hle : C.card ≤ n := by
    have h1 : C.card ≤ Fintype.card (ZMod n) := Finset.card_le_univ (s := C)
    rwa [ZMod.card] at h1
  have hkey : n * (n - C.card) + n * C.card = n ^ 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    exact (Nat.pow_two n).symm
  ring_nf at hkey ⊢
  omega

  end PlaneBox