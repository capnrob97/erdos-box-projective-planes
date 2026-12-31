import PlaneBox.Defs

/-! # Two small counting lemmas for q = 2, proved by Floyd. -/

namespace PlaneBox

theorem two_mul_le (h : ℕ) : 2 * h ≤ 3 + h.choose 2 := by
  rcases h with (_ | _ | h)
  · norm_num
  · norm_num
  · induction h with
    | zero => norm_num
    | succ h ih =>
      have hstep : h.succ.succ.succ.choose 2 = h + 2 + (h + 2).choose 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [hstep, Nat.mul_succ]
      have h_small : 2 ≤ h.succ.succ := by omega
      linarith [ih, h_small]

theorem no_such_counts {ι : Type*} [Fintype ι] (f : ι → ℕ) (hc : Fintype.card ι = 49)
    (h1 : ∑ i, f i = 112) (h2 : ∑ i, (f i).choose 2 ≤ 63) : False := by
  have hsum : ∑ i, 2 * f i ≤ ∑ i, (3 + (f i).choose 2) :=
    Finset.sum_le_sum fun i _ => two_mul_le (f i)
  have hleft : ∑ i, 2 * f i = 2 * ∑ i, f i := by rw [Finset.mul_sum]
  have hright : ∑ i, (3 + (f i).choose 2) = 3 * Fintype.card ι + ∑ i, (f i).choose 2 := by
    simp [Finset.sum_add_distrib, Nat.mul_comm]
  have hcontra : 224 ≤ 210 := by
    have hsum2 : 224 ≤ 3 * 49 + ∑ i, (f i).choose 2 := by
      rw [h1] at hleft
      rw [hc] at hright
      rwa [hleft, hright] at hsum
    calc 224 ≤ 3 * 49 + ∑ i, (f i).choose 2 := hsum2
      _ ≤ 3 * 49 + 63 := Nat.add_le_add_left h2 (3 * 49)
      _ = 210 := by norm_num
  omega

end PlaneBox
