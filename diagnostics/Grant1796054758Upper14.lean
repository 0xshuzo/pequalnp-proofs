import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_98963 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1521995944239790079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446744051982065888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [3,0]⟩, ⟨.and, [5,2]⟩, ⟨.or, [6,7]⟩, ⟨.and, [4,0]⟩, ⟨.or, [1,9]⟩, ⟨.and, [8,10]⟩, ⟨.not, [11]⟩, ⟨.or, [2,5]⟩, ⟨.or, [1,5]⟩, ⟨.or, [2,3]⟩, ⟨.and, [14,15]⟩, ⟨.or, [0,16]⟩, ⟨.or, [17,4]⟩, ⟨.and, [13,18]⟩], 12⟩
  refine ⟨C, ?_, by decide, ?_, 12, 19, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro k g hg
    by_cases hk : k < 14
    · interval_cases k <;> simp [C] at hg <;> subst g <;>
        intro a ha <;> simp at ha <;> omega
    · have hlen : C.gates.length ≤ k := by change 14 ≤ k; omega
      rw [List.getElem?_eq_none hlen] at hg
      contradiction
  · decide +kernel
  · decide +kernel
