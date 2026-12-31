import PlaneBox.Family
import PlaneBox.Seven
import PlaneBox.MoreSets

/-!
# Examples: four and five layers
-/

namespace PlaneBox

/-- Four layers, q = 7, n = 57. -/
theorem exact_four_57 :
    IsGreatest (Sizes3 4 57 57) (57 ^ 2 + 6 * (57 * (7 + 1))) := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [← hchoose]
  exact exact_of_tables (a := 4) (n := 57) (q := 7) (m := 6)
    (by decide) (by decide) (by decide)
    Seven.T Seven.T_disjoint Seven.T_rectFree Seven.T_card

/-- Four layers, q = 9, n = 91. -/
theorem exact_four_91 :
    IsGreatest (Sizes3 4 91 91) (91 ^ 2 + 6 * (91 * (9 + 1))) := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [← hchoose]
  obtain ⟨hD, hT, hc⟩ := Sets.six_91
  exact exact_of_sets (a := 4) (n := 91) (q := 9) (m := 6)
    (by decide) (by decide) (by decide) Sets.S91 hT hD hc

/-- Four layers, q = 11, n = 133. -/
theorem exact_four_133 :
    IsGreatest (Sizes3 4 133 133) (133 ^ 2 + 6 * (133 * (11 + 1))) := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [← hchoose]
  obtain ⟨hD, hT, hc⟩ := Sets.six_133
  exact exact_of_sets (a := 4) (n := 133) (q := 11) (m := 6)
    (by decide) (by decide) (by decide) Sets.S133 hT hD hc

/-- Four layers, q = 13, n = 183. -/
theorem exact_four_183 :
    IsGreatest (Sizes3 4 183 183) (183 ^ 2 + 6 * (183 * (13 + 1))) := by
  have hchoose : Nat.choose 4 2 = 6 := by decide
  rw [← hchoose]
  obtain ⟨hD, hT, hc⟩ := Sets.six_183
  exact exact_of_sets (a := 4) (n := 183) (q := 13) (m := 6)
    (by decide) (by decide) (by decide) Sets.S183 hT hD hc

/-- Five layers, q = 13, n = 183. -/
theorem exact_five_183 :
    IsGreatest (Sizes3 5 183 183) (183 ^ 2 + 10 * (183 * (13 + 1))) := by
  have hchoose : Nat.choose 5 2 = 10 := by decide
  rw [← hchoose]
  exact exact_of_sets (a := 5) (n := 183) (q := 13) (m := 10)
    (by decide) (by decide) (by decide)
    Sets.Ten.X Sets.Ten.ten_disjoint Sets.Ten.ten_distinct Sets.Ten.ten_card

end PlaneBox
