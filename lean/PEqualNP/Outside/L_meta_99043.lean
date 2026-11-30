import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99043 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23981993579852799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17197782981199711232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0,4]⟩, ⟨.and, [1,3]⟩, ⟨.and, [0,1]⟩, ⟨.and, [2,5]⟩, ⟨.and, [8,9]⟩, ⟨.or, [6,7]⟩, ⟨.or, [11,10]⟩, ⟨.and, [3,4]⟩, ⟨.or, [12,13]⟩, ⟨.not, [14]⟩], 15⟩
  refine ⟨C, ?_, by decide, ?_, 15, 12, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro k g hg
    by_cases hk : k < 10
    · interval_cases k <;> simp [C] at hg <;> subst g <;>
        intro a ha <;> simp at ha <;> omega
    · have hlen : C.gates.length ≤ k := by change 10 ≤ k; omega
      rw [List.getElem?_eq_none hlen] at hg
      contradiction
  · decide +kernel
  · decide +kernel
