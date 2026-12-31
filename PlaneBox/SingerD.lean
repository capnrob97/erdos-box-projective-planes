import PlaneBox.Defs2

namespace PlaneBox

theorem exists_fields_singer {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F K : Type) (_ : Field F) (_ : Fintype F) (_ : Field K) (_ : Fintype K) (_ : Algebra F K)
      (g : Kˣ), Fintype.card F = q ∧ Module.finrank F K = 3 ∧ ∀ x : Kˣ, x ∈ Subgroup.zpowers g := by
  obtain ⟨p, j, hp, hjpos, hj⟩ := hq
  haveI : Fact (Nat.Prime p) := ⟨hp.nat_prime⟩
  let F := GaloisField p j
  haveI : Fintype F := Fintype.ofFinite _
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card _ _ (by omega), hj]
  let K := FiniteField.Extension F p 3
  haveI : Fintype K := Fintype.ofFinite _
  have hfin : Module.finrank F K = 3 := FiniteField.finrank_extension F p 3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  exact ⟨F, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, g,
    hcardF, hfin, hg⟩

end PlaneBox
