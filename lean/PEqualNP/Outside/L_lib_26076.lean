import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26076

lemma literal_pullback (assignment : ℕ → Bool) (mapping : ℕ → ℕ) (literal : ℕ) :
    ((assignment (mapping (literal / 2) / 2) != (mapping (literal / 2) % 2 == 1)) !=
        (literal % 2 == 1)) =
      (assignment ((2 * (mapping (literal / 2) / 2) +
        (mapping (literal / 2) % 2 + literal % 2) % 2) / 2) !=
        ((2 * (mapping (literal / 2) / 2) +
          (mapping (literal / 2) % 2 + literal % 2) % 2) % 2 == 1)) := by
  have mapped_lt : mapping (literal / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
  have literal_lt : literal % 2 < 2 := Nat.mod_lt _ (by decide)
  have sum_lt : (mapping (literal / 2) % 2 + literal % 2) % 2 < 2 :=
    Nat.mod_lt _ (by decide)
  have quotient :
      (2 * (mapping (literal / 2) / 2) +
        (mapping (literal / 2) % 2 + literal % 2) % 2) / 2 =
        mapping (literal / 2) / 2 := by omega
  have remainder :
      (2 * (mapping (literal / 2) / 2) +
        (mapping (literal / 2) % 2 + literal % 2) % 2) % 2 =
        (mapping (literal / 2) % 2 + literal % 2) % 2 := by omega
  rw [quotient, remainder]
  have mapped_cases : mapping (literal / 2) % 2 = 0 ∨
      mapping (literal / 2) % 2 = 1 := by omega
  have literal_cases : literal % 2 = 0 ∨ literal % 2 = 1 := by omega
  rcases mapped_cases with mapped_eq | mapped_eq <;>
    rcases literal_cases with literal_eq | literal_eq <;>
    cases value_eq : assignment (mapping (literal / 2) / 2) <;>
    simp [mapped_eq, literal_eq, value_eq]

lemma map_getD_in_bounds (literals : List ℕ) (mapping : ℕ → ℕ) (index : ℕ)
    (in_bounds : index < literals.length) :
    (literals.map mapping).getD index 0 = mapping (literals.getD index 0) := by
  induction literals generalizing index with
  | nil => simp at in_bounds
  | cons literal literals induction_hypothesis =>
      cases index with
      | zero => rfl
      | succ index =>
          exact induction_hypothesis index (by simpa using in_bounds)

end PEqualNP.Outside.L_lib_26076

theorem PEqualNP.Outside.L_lib_26076 : (∀ (Cl Cp : List (List ℕ)) (f : ℕ → ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  minl Cl → Cp.length = Cl.length →
  (∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (img f) = Cl.getD c []) →
  minl Cp) := by
  intro Cl Cp f
  dsimp only
  intro minimal length_eq image_eq clause clause_lt
  obtain ⟨assignment, satisfies⟩ := minimal clause (by omega)
  refine ⟨fun source_var => assignment (f source_var / 2) != (f source_var % 2 == 1), ?_⟩
  intro other other_lt different_clause
  obtain ⟨first, first_lt, second, second_lt, different_values⟩ :=
    satisfies other (by omega) different_clause
  have mapped := image_eq other other_lt
  have clause_length : (Cp.getD other []).length = (Cl.getD other []).length := by
    simpa only [List.length_map] using congrArg List.length mapped
  have first_lt_source : first < (Cp.getD other []).length := by omega
  have second_lt_source : second < (Cp.getD other []).length := by omega
  refine ⟨first, first_lt_source, second, second_lt_source, ?_⟩
  have value_eq (position : ℕ) (position_lt : position < (Cp.getD other []).length) :
      ((assignment (f ((Cp.getD other []).getD position 0 / 2) / 2) !=
          (f ((Cp.getD other []).getD position 0 / 2) % 2 == 1)) !=
          ((Cp.getD other []).getD position 0 % 2 == 1)) =
        (assignment ((Cl.getD other []).getD position 0 / 2) !=
          ((Cl.getD other []).getD position 0 % 2 == 1)) := by
    rw [← mapped, PEqualNP.Outside.L_lib_26076.map_getD_in_bounds _ _ _ position_lt]
    exact PEqualNP.Outside.L_lib_26076.literal_pullback assignment f
      ((Cp.getD other []).getD position 0)
  rw [value_eq first first_lt_source, value_eq second second_lt_source]
  exact different_values
