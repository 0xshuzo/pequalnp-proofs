import PEqualNP.Defs

theorem Joint98981.control16 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35878710988996479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403832151735296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.and, [0,2]⟩, ⟨.and, [5,3]⟩, ⟨.or, [6,7]⟩, ⟨.and, [1,0]⟩, ⟨.and, [4,3]⟩, ⟨.or, [9,10]⟩, ⟨.and, [8,11]⟩, ⟨.or, [3,4]⟩, ⟨.and, [13,2]⟩, ⟨.or, [4,5]⟩, ⟨.and, [15,0]⟩, ⟨.or, [3,5]⟩, ⟨.and, [17,1]⟩, ⟨.or, [16,18]⟩, ⟨.or, [14,19]⟩, ⟨.not, [12]⟩], 21⟩
  refine ⟨C, ?_, by decide, ?_, 21, 20, by decide, by decide, ?_, ?_⟩
  · intro g hg
    simp [C] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro k g hg
    by_cases hk : k < 16
    · interval_cases k <;> simp [C] at hg <;> subst g <;>
        intro a ha <;> simp at ha <;> omega
    · have hlen : C.gates.length ≤ k := by change 16 ≤ k; omega
      rw [List.getElem?_eq_none hlen] at hg
      contradiction
  · decide +kernel
  · decide +kernel
