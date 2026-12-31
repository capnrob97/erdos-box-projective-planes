import PlaneBox.Defs

/-!
# Lists of disjoint perfect difference sets
-/

namespace PlaneBox.Sets

/-- It is enough to count the differences: if they are all different, D has distinct differences. -/
theorem distinct_of_card {n : ℕ} (D : Finset (ZMod n))
    (h : (D.offDiag.image fun x => x.1 - x.2).card = D.offDiag.card) : DistinctDiffs D := by
  have hinj : Set.InjOn (fun (x : ZMod n × ZMod n) => x.1 - x.2) (↑D.offDiag : Set (ZMod n × ZMod n)) := by
    simpa using (Finset.card_image_iff).mp h
  intro a ha b hb c hc d hd heq
  by_cases hab : a = b
  · exact Or.inl hab
  · have hcd : c ≠ d := by
      intro hcd
      have h0 : a - b = 0 := by simpa [hcd] using heq
      have hab' : a = b := by
        have h1 : a = a - b + b := by rw [sub_add_cancel]
        rwa [h0, zero_add] at h1
      exact hab hab'
    have h_ab : (a, b) ∈ ↑D.offDiag := by simpa using (Finset.mem_offDiag (s := D) (x := (a, b))).mpr ⟨ha, hb, hab⟩
    have h_cd : (c, d) ∈ ↑D.offDiag := by simpa using (Finset.mem_offDiag (s := D) (x := (c, d))).mpr ⟨hc, hd, hcd⟩
    have h_pair : (a, b) = (c, d) := by
      refine hinj ?_ ?_ ?_
      · exact h_ab
      · exact h_cd
      · simpa using heq
    rcases h_pair with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, rfl⟩

/-- Six sets for q = 9, n = 91. -/
def S91 : Fin 6 → Finset (ZMod 91) := ![
  {0, 2, 3, 13, 17, 33, 38, 45, 67, 85},
  {5, 9, 19, 20, 22, 28, 46, 68, 75, 80},
  {7, 8, 12, 14, 34, 42, 51, 74, 84, 87},
  {10, 16, 24, 26, 31, 59, 77, 78, 81, 90},
  {18, 27, 35, 55, 57, 61, 62, 73, 76, 86},
  {21, 32, 41, 47, 48, 66, 69, 71, 79, 83}]

theorem six_91 : (∀ i, DistinctDiffs (S91 i)) ∧ (∀ i j, i ≠ j → Disjoint (S91 i) (S91 j)) ∧
    ∀ i, (S91 i).card = 9 + 1 := by
  set_option maxRecDepth 50000 in
  set_option maxHeartbeats 4000000 in
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply distinct_of_card
    revert i
    decide
  · decide
  · decide

/-- Six sets for q = 11, n = 133. -/
def S133 : Fin 6 → Finset (ZMod 133) := ![
  {0, 2, 6, 27, 34, 39, 49, 57, 58, 93, 119, 122},
  {3, 10, 11, 15, 35, 38, 78, 88, 97, 99, 114, 130},
  {5, 40, 41, 45, 52, 55, 71, 73, 79, 96, 116, 125},
  {7, 32, 42, 54, 80, 81, 95, 98, 100, 104, 111, 132},
  {19, 53, 65, 68, 69, 94, 101, 107, 112, 121, 129, 131},
  {25, 29, 43, 51, 60, 62, 63, 87, 92, 102, 108, 115}]

theorem six_133 : (∀ i, DistinctDiffs (S133 i)) ∧ (∀ i j, i ≠ j → Disjoint (S133 i) (S133 j)) ∧
    ∀ i, (S133 i).card = 11 + 1 := by
  set_option maxRecDepth 50000 in
  set_option maxHeartbeats 4000000 in
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply distinct_of_card
    revert i
    decide
  · decide
  · decide

/-- Six sets for q = 13, n = 183. -/
def S183 : Fin 6 → Finset (ZMod 183) := ![
  {0, 1, 11, 20, 23, 56, 60, 73, 94, 108, 137, 152, 176, 178},
  {6, 26, 40, 84, 90, 95, 119, 121, 149, 157, 166, 167, 170, 182},
  {8, 41, 42, 51, 72, 97, 100, 104, 112, 117, 123, 139, 141, 177},
  {12, 16, 21, 54, 75, 78, 98, 130, 146, 148, 158, 159, 165, 173},
  {14, 28, 48, 55, 67, 70, 71, 80, 88, 116, 118, 142, 147, 153},
  {22, 25, 34, 44, 45, 50, 52, 76, 91, 120, 134, 155, 168, 172}]

set_option maxRecDepth 100000 in
private theorem t0 : DistinctDiffs (S183 0) := distinct_of_card _ (by decide)

set_option maxRecDepth 100000 in
private theorem t1 : DistinctDiffs (S183 1) := distinct_of_card _ (by decide)

set_option maxRecDepth 100000 in
private theorem t2 : DistinctDiffs (S183 2) := distinct_of_card _ (by decide)

set_option maxRecDepth 100000 in
private theorem t3 : DistinctDiffs (S183 3) := distinct_of_card _ (by decide)

set_option maxRecDepth 100000 in
private theorem t4 : DistinctDiffs (S183 4) := distinct_of_card _ (by decide)

set_option maxRecDepth 100000 in
private theorem t5 : DistinctDiffs (S183 5) := distinct_of_card _ (by decide)

theorem six_183 : (∀ i, DistinctDiffs (S183 i)) ∧ (∀ i j, i ≠ j → Disjoint (S183 i) (S183 j)) ∧
    ∀ i, (S183 i).card = 13 + 1 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 4000000 in
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exact t0
    exact t1
    exact t2
    exact t3
    exact t4
    exact t5
  · decide
  · decide

namespace Ten

/-- Ten sets for q = 13, n = 183: one for each pair of 5 layers. -/
def X : Fin 10 → Finset (ZMod 183) := ![
  {22, 28, 32, 65, 83, 100, 121, 129, 130, 132, 145, 152, 157, 171},
  {7, 29, 63, 90, 102, 105, 109, 111, 125, 149, 154, 162, 179, 180},
  {18, 49, 50, 54, 74, 76, 88, 91, 97, 104, 137, 148, 156, 166},
  {3, 8, 12, 26, 27, 39, 87, 93, 95, 133, 136, 158, 165, 175},
  {13, 20, 30, 36, 60, 69, 71, 89, 114, 117, 169, 177, 181, 182},
  {2, 6, 9, 51, 78, 101, 106, 107, 115, 131, 141, 153, 172, 174},
  {19, 35, 53, 55, 61, 72, 84, 85, 94, 99, 139, 142, 146, 167},
  {1, 16, 33, 40, 58, 59, 67, 70, 80, 103, 108, 164, 168, 170},
  {0, 4, 17, 38, 52, 81, 96, 120, 122, 127, 128, 138, 147, 150},
  {14, 31, 43, 57, 64, 66, 79, 82, 113, 119, 123, 124, 143, 151}]

/-- One lemma for any `D`: if every off-diagonal difference `a - b` (`a ≠ b`) is
distinct — i.e. the difference map has full-cardinality image on `D.offDiag` —
then `DistinctDiffs D` holds. -/
lemma distinctDiffs_of_offDiag {n : ℕ} {D : Finset (ZMod n)}
    (h : ((D.offDiag).image (fun p : ZMod n × ZMod n => p.1 - p.2)).card = D.offDiag.card) :
    DistinctDiffs D := by
  have hinj : Set.InjOn (fun p : ZMod n × ZMod n => p.1 - p.2) (D.offDiag : Set _) :=
    Finset.card_image_iff.mp h
  intro a ha b hb c hc d hd hab
  by_cases hab' : a = b
  · exact Or.inl hab'
  · refine Or.inr ?_
    have hne : c ≠ d := by
      intro hcd
      apply hab'
      rw [← sub_eq_zero, hab, hcd]
      simp
    have hm1 : (a, b) ∈ (D.offDiag : Set (ZMod n × ZMod n)) :=
      Finset.mem_offDiag.mpr ⟨ha, hb, hab'⟩
    have hm2 : (c, d) ∈ (D.offDiag : Set (ZMod n × ZMod n)) :=
      Finset.mem_offDiag.mpr ⟨hc, hd, hne⟩
    have hprod : (a, b) = (c, d) := hinj hm1 hm2 hab
    exact ⟨congrArg Prod.fst hprod, congrArg Prod.snd hprod⟩

set_option maxRecDepth 100000 in
private theorem td0 : DistinctDiffs (X 0) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td1 : DistinctDiffs (X 1) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td2 : DistinctDiffs (X 2) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td3 : DistinctDiffs (X 3) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td4 : DistinctDiffs (X 4) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td5 : DistinctDiffs (X 5) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td6 : DistinctDiffs (X 6) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td7 : DistinctDiffs (X 7) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td8 : DistinctDiffs (X 8) := distinctDiffs_of_offDiag (by decide)
set_option maxRecDepth 100000 in
private theorem td9 : DistinctDiffs (X 9) := distinctDiffs_of_offDiag (by decide)

theorem ten_distinct : ∀ i, DistinctDiffs (X i) := by
  intro i
  fin_cases i
  · exact td0
  · exact td1
  · exact td2
  · exact td3
  · exact td4
  · exact td5
  · exact td6
  · exact td7
  · exact td8
  · exact td9

theorem ten_disjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
  set_option maxRecDepth 50000 in
  set_option maxHeartbeats 4000000 in
  decide

theorem ten_card : ∀ i, (X i).card = 13 + 1 := by
  intro i
  fin_cases i <;> decide

end Ten

end PlaneBox.Sets
