import PlaneBox

/-!
# Check file

Restates every result in plain form. If a theorem said anything weaker or different, this file
would not compile. At the end it prints the axioms used by each theorem.

These are the ten check files that were frozen before the proofs were written, put together.
-/

open PlaneBox

/-! ## Three layers: the main theorem, and why q = 2 is different -/

/-- (a) Three disjoint tables of the largest size are enough; they need not come from
sets of numbers modulo n. -/
example {n q : ℕ} (hn : n = q ^ 2 + q + 1) (A B C : Finset (Fin n × Fin n))
    (hA : RectFree A) (hB : RectFree B) (hC : RectFree C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (cA : A.card = n * (q + 1)) (cB : B.card = n * (q + 1)) (cC : C.card = n * (q + 1)) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.isGreatest_of_planes hn A B C hA hB hC hAB hAC hBC cA cB cC

/-- (b) The final theorem for every prime power except 2. -/
example {n q : ℕ} (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (h3 : 3 ≤ q) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.exact_all hn hq h3

/-- (c) For q = 2 the formula is false: the number 7² + 3 · 21 = 112 is too large. -/
example : ¬ IsGreatest (Sizes3 3 7 7) (7 ^ 2 + 3 * (7 * (2 + 1))) :=
  PlaneBox.not_two

/-! ## Any number of layers -/

example {q : ℕ} (hq : IsPrimePow q) :
    ∃ T : Fin q → Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)),
      (∀ k l, k ≠ l → Disjoint (T k) (T l)) ∧ (∀ k, RectFree2 (T k)) ∧
      ∀ k, (T k).card = (q ^ 2 + q) * (q + 1) :=
  PlaneBox.strip_tables hq

example {q : ℕ} (P : Finset (Fin (q ^ 2 + q + 1) × Fin (q ^ 2 + q)))
    (hP : RectFree2 P) : P.card ≤ (q ^ 2 + q) * (q + 1) :=
  PlaneBox.strip_bound P hP

example {a q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) :
    IsGreatest (Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) ↔
    a.choose 2 ≤ q :=
  PlaneBox.many_layers ha hq

example {a n q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) (hn : n = q ^ 2 + q + 1)
    (h : a.choose 2 ≤ q) :
    n ^ 2 + a.choose 2 * ((n - 1) * (q + 1)) ∈ Sizes3 a n n ∧
    ∀ s ∈ Sizes3 a n n, s ≤ n ^ 2 + a.choose 2 * (n * (q + 1)) :=
  PlaneBox.many_layers_square ha hq hn h

/-! ## Examples with four and five layers, and what the theorem means -/

example :
    IsGreatest (PlaneBox.Sizes3 4 57 57) (57 ^ 2 + 6 * (57 * (7 + 1))) :=
  PlaneBox.exact_four_57

example :
    IsGreatest (PlaneBox.Sizes3 4 91 91) (91 ^ 2 + 6 * (91 * (9 + 1))) :=
  PlaneBox.exact_four_91

example :
    IsGreatest (PlaneBox.Sizes3 4 133 133) (133 ^ 2 + 6 * (133 * (11 + 1))) :=
  PlaneBox.exact_four_133

example :
    IsGreatest (PlaneBox.Sizes3 4 183 183) (183 ^ 2 + 6 * (183 * (13 + 1))) :=
  PlaneBox.exact_four_183

example :
    IsGreatest (PlaneBox.Sizes3 5 183 183) (183 ^ 2 + 10 * (183 * (13 + 1))) :=
  PlaneBox.exact_five_183

example {a : ℕ} (ha : 0 < a) (N : ℕ) :
    ∃ q, N ≤ q ∧ q.Prime ∧ IsGreatest (PlaneBox.Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) :=
  PlaneBox.infinitely_many ha N

example {a : ℕ} (ha : 0 < a) :
    {q : ℕ | IsPrimePow q ∧ ¬ IsGreatest (PlaneBox.Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1)))}.Finite :=
  PlaneBox.finitely_many_exceptions ha

example {a q : ℕ} (ha : 0 < a) (hq : IsPrimePow q) :
    IsGreatest (PlaneBox.Sizes3 a (q ^ 2 + q + 1) (q ^ 2 + q))
      ((q ^ 2 + q + 1) * (q ^ 2 + q) + a.choose 2 * ((q ^ 2 + q) * (q + 1))) ↔
    a * (a - 1) ≤ 2 * q :=
  PlaneBox.exact_iff_mul ha hq

/-! ## The general rule for layers with two different sides -/

example {a b c M : ℕ} (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    (S : Finset (Fin a × Fin b × Fin c)) (hS : ¬ HasBox3 S) :
    S.card ≤ b * c + a.choose 2 * M := PlaneBox.card_le_tables hM S hS

example {a b c m : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin b × Fin c))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree2 (T i j)) (hm : ∀ i j, i < j → (T i j).card = m) :
    b * c + a.choose 2 * m ∈ Sizes3 a b c := PlaneBox.block_of_tables ha T hT hR hm

example {a b c M : ℕ} (hM : ∀ P : Finset (Fin b × Fin c), RectFree2 P → P.card ≤ M)
    (h : b * c + a.choose 2 * M ∈ Sizes3 a b c) : a.choose 2 * M ≤ b * c :=
  PlaneBox.room_of_block hM h

example {b c : ℕ} (P : Finset (Fin b × Fin c)) : RectFree2 P ↔
    ∀ x₁ x₂ y₁ y₂, x₁ < x₂ → y₁ < y₂ →
    ¬ ((x₁, y₁) ∈ P ∧ (x₁, y₂) ∈ P ∧ (x₂, y₁) ∈ P ∧ (x₂, y₂) ∈ P) := Iff.rfl

/-! ## Blocks built from disjoint tables; four layers for q = 8 -/

example {a n m : ℕ} (ha : 0 < a) (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hm : ∀ i j, i < j → (T i j).card = m) :
    (thick T).card = n ^ 2 + a.choose 2 * m :=
  PlaneBox.thick_card ha T hT hm

example {a n q : ℕ} (ha : 0 < a) (hn : n = q ^ 2 + q + 1)
    (T : Fin a → Fin a → Finset (Fin n × Fin n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l))
    (hR : ∀ i j, i < j → RectFree (T i j))
    (hm : ∀ i j, i < j → (T i j).card = n * (q + 1)) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) :=
  PlaneBox.exact_layers ha hn T hT hR hm

example {a n q : ℕ} [NeZero n] (ha : 0 < a) (hn : n = q ^ 2 + q + 1)
    (D : Fin a → Fin a → Finset (ZMod n))
    (hT : ∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (D i j) (D k l))
    (hD : ∀ i j, i < j → DistinctDiffs (D i j))
    (hm : ∀ i j, i < j → (D i j).card = q + 1) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) :=
  PlaneBox.exact_layers_of_sets ha hn D hT hD hm

example :
    IsGreatest (Sizes3 4 73 73) (73 ^ 2 + 6 * (73 * (8 + 1))) :=
  PlaneBox.exact_four_73

/-! ## Exactly when the formula holds, square layers -/

example {a n q : ℕ} (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S)
    (hc : S.card = n ^ 2 + a.choose 2 * (n * (q + 1))) :
    ∃ T : Fin a → Fin a → Finset (Fin n × Fin n),
      (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l)) ∧
      (∀ i j, i < j → RectFree (T i j)) ∧ ∀ i j, i < j → (T i j).card = n * (q + 1) :=
  PlaneBox.tables_of_block hn S hS hc

example {a n q : ℕ} (ha : 0 < a) (hn : n = q ^ 2 + q + 1) :
    IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1))) ↔
    ∃ T : Fin a → Fin a → Finset (Fin n × Fin n),
      (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → Disjoint (T i j) (T k l)) ∧
      (∀ i j, i < j → RectFree (T i j)) ∧ ∀ i j, i < j → (T i j).card = n * (q + 1) :=
  PlaneBox.exact_iff ha hn

example {a n q : ℕ} (hq : 0 < q) (hn : n = q ^ 2 + q + 1)
    (h : IsGreatest (Sizes3 a n n) (n ^ 2 + a.choose 2 * (n * (q + 1)))) : a.choose 2 ≤ q :=
  PlaneBox.choose_le_of_exact hq hn h

/-! ## Three layers: the parts of the proof by size -/

/-- (a) The three small sizes with sets written out. -/
example : IsGreatest (Sizes3 3 57 57) (57 ^ 2 + 3 * (57 * (7 + 1))) :=
  PlaneBox.exact_57

example : IsGreatest (Sizes3 3 73 73) (73 ^ 2 + 3 * (73 * (8 + 1))) :=
  PlaneBox.exact_73

example : IsGreatest (Sizes3 3 273 273) (273 ^ 2 + 3 * (273 * (16 + 1))) :=
  PlaneBox.exact_273

/-- (b) Odd prime powers from 9 on. -/
example {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (ho : Odd q)
    (h9 : 9 ≤ q) : IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.exact_odd hn hq ho h9

/-- (c) Powers of 2 from 32 on. -/
example {n q k : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hk : q = 2 ^ k)
    (h32 : 32 ≤ q) : IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.exact_even hn hk h32

/-- (d) The final theorem: every prime power q ≥ 5. -/
example {n q : ℕ} (hn : n = q ^ 2 + q + 1) (hq : IsPrimePow q) (h5 : 5 ≤ q) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.exact_plane hn hq h5

/-! ## Three layers: the upper limit and the construction -/

example {a n q : ℕ} (hn : n = q ^ 2 + q + 1)
    (S : Finset (Fin a × Fin n × Fin n)) (hS : ¬ HasBox3 S) :
    S.card ≤ n ^ 2 + a.choose 2 * (n * (q + 1)) :=
  PlaneBox.card_le_plane hn S hS

example {n : ℕ} [NeZero n] (A B C : Finset (ZMod n))
    (hA : DistinctDiffs A) (hB : DistinctDiffs B) (hC : DistinctDiffs C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    n ^ 2 + n * (A.card + B.card + C.card) ∈ Sizes3 3 n n :=
  PlaneBox.exists_block A B C hA hB hC hAB hAC hBC

example {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1)
    (A B C : Finset (ZMod n))
    (hA : DistinctDiffs A) (hB : DistinctDiffs B) (hC : DistinctDiffs C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (cA : A.card = q + 1) (cB : B.card = q + 1) (cC : C.card = q + 1) :
    IsGreatest (Sizes3 3 n n) (n ^ 2 + 3 * (n * (q + 1))) :=
  PlaneBox.isGreatest_of_sets hn A B C hA hB hC hAB hAC hBC cA cB cC

example : IsGreatest (Sizes3 3 31 31) (31 ^ 2 + 3 * (31 * 6)) :=
  PlaneBox.exact_31

/-! ## Singer sets -/

/-- (a) Membership can be tested with any exponent, not only the one below `n`. -/
example {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (m : ℕ) :
    ((m : ZMod n) ∈ singerSet F g n ↔ Algebra.trace F K ((g ^ m : Kˣ) : K) = 0) :=
  PlaneBox.mem_singerSet hn hq h3 g hg m

/-- (b) The set has `q + 1` members. -/
example {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    (singerSet F g n).card = q + 1 :=
  PlaneBox.card_singerSet hn hq h3 g hg

/-- (c) Every nonzero difference comes from one pair only. -/
example {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {n q : ℕ} [NeZero n]
    (hn : n = q ^ 2 + q + 1) (hq : Fintype.card F = q) (h3 : Module.finrank F K = 3)
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) :
    DistinctDiffs (singerSet F g n) :=
  PlaneBox.distinctDiffs_singerSet hn hq h3 g hg

/-- (d) Such fields exist for every prime power. -/
example {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : Field K) (_ : Fintype K) (_ : Algebra F K)
      (g : Kˣ), Fintype.card F = q ∧ Module.finrank F K = 3 ∧ ∀ x : Kˣ, x ∈ Subgroup.zpowers g :=
  PlaneBox.exists_fields hq

/-! ## From one set to three disjoint sets -/

/-- (a) Multiplying by a unit and moving keeps the differences different, and the size. -/
example {n : ℕ} [NeZero n] {D : Finset (ZMod n)} (hD : DistinctDiffs D)
    {t : ZMod n} (ht : IsUnit t) (s : ZMod n) :
    DistinctDiffs (D.image (fun x => t * x + s)) ∧ (D.image (fun x => t * x + s)).card = D.card :=
  PlaneBox.distinctDiffs_affine hD ht s

/-- (b) If no shift has more than M hits, then many shifts have none. -/
example {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) {D : Finset (ZMod n)}
    (hD : DistinctDiffs D) (hc : D.card = q + 1) {t : ZMod n} (ht : IsUnit t) (M : ℕ)
    (hM : ∀ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ≤ M) :
    q ^ 2 + q ≤ M * (Finset.univ.filter (fun s : ZMod n => ∀ k ∈ D, s + t * k ∉ D)).card + M * q :=
  PlaneBox.many_empty_shifts hn hD hc ht M hM

/-- (c) Two large sets have members s and t whose sum is not a sum of two members of D. -/
example {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : 9 ≤ q)
    {D : Finset (ZMod n)} (hD : DistinctDiffs D) (hc : D.card = q + 1) (S T : Finset (ZMod n))
    (hw : 4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (S.card * T.card)) :
    ∃ s ∈ S, ∃ t ∈ T, ∀ x ∈ D, s + t - x ∉ D :=
  PlaneBox.exists_not_sum hn hq hD hc S T hw

/-- (d) Three disjoint sets: D itself, t D + s, and r - D. -/
example {n q : ℕ} [NeZero n] (hn : n = q ^ 2 + q + 1) (hq : 9 ≤ q)
    {D : Finset (ZMod n)} (hD : DistinctDiffs D) (hc : D.card = q + 1) {t : ZMod n} (ht : IsUnit t)
    (M N : ℕ) (hM : ∀ s : ZMod n, (D.filter (fun k => s + t * k ∈ D)).card ≤ M)
    (hN : ∀ s : ZMod n, (D.filter (fun k => s + -t * k ∈ D)).card ≤ N)
    (hnum : ∀ a b : ℝ, (q : ℝ) ^ 2 + q ≤ M * a + M * q → (q : ℝ) ^ 2 + q ≤ N * b + N * q →
      4 * ((q : ℝ) ^ 2 + q + 1) ^ 2 * (q + 3) < 3 * q * (q - 1) ^ 2 * (a * b)) :
    ∃ B C : Finset (ZMod n), DistinctDiffs B ∧ DistinctDiffs C ∧ Disjoint D B ∧ Disjoint D C
      ∧ Disjoint B C ∧ B.card = q + 1 ∧ C.card = q + 1 :=
  PlaneBox.exists_three_sets hn hq hD hc ht M N hM hN hnum

/-! ## Axioms -/

#print axioms PlaneBox.isGreatest_of_planes
#print axioms PlaneBox.exact_all
#print axioms PlaneBox.not_two
#print axioms PlaneBox.strip_bound
#print axioms PlaneBox.many_layers
#print axioms PlaneBox.many_layers_square
#print axioms PlaneBox.strip_tables
#print axioms PlaneBox.exact_four_57
#print axioms PlaneBox.exact_four_91
#print axioms PlaneBox.exact_four_133
#print axioms PlaneBox.exact_four_183
#print axioms PlaneBox.exact_five_183
#print axioms PlaneBox.infinitely_many
#print axioms PlaneBox.finitely_many_exceptions
#print axioms PlaneBox.exact_iff_mul
#print axioms PlaneBox.card_le_tables
#print axioms PlaneBox.block_of_tables
#print axioms PlaneBox.room_of_block
#print axioms PlaneBox.thick_card
#print axioms PlaneBox.exact_layers
#print axioms PlaneBox.exact_layers_of_sets
#print axioms PlaneBox.exact_four_73
#print axioms PlaneBox.tables_of_block
#print axioms PlaneBox.exact_iff
#print axioms PlaneBox.choose_le_of_exact
#print axioms PlaneBox.exact_57
#print axioms PlaneBox.exact_73
#print axioms PlaneBox.exact_273
#print axioms PlaneBox.exact_odd
#print axioms PlaneBox.exact_even
#print axioms PlaneBox.exact_plane
#print axioms PlaneBox.card_le_plane
#print axioms PlaneBox.exists_block
#print axioms PlaneBox.isGreatest_of_sets
#print axioms PlaneBox.exact_31
#print axioms PlaneBox.mem_singerSet
#print axioms PlaneBox.card_singerSet
#print axioms PlaneBox.distinctDiffs_singerSet
#print axioms PlaneBox.exists_fields
#print axioms PlaneBox.distinctDiffs_affine
#print axioms PlaneBox.many_empty_shifts
#print axioms PlaneBox.exists_not_sum
#print axioms PlaneBox.exists_three_sets
