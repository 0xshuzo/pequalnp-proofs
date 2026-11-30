import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99067

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_99067

open PEqualNP.Outside.L_meta_99067 in
theorem PEqualNP.Outside.L_meta_99067 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (18764718355327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446686903393635328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨witness, ?_, by decide, ?_, 13, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · intro k g hk
    have h : k < witness.gates.length := (List.getElem?_eq_some_iff.mp hk).1
    change k < 12 at h
    interval_cases k <;> simp [witness] at hk <;> subst g <;> decide
