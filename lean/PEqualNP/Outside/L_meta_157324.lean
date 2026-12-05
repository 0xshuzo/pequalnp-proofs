import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157324

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [10, 12]⟩], 13⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (578721348345137164 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157324

theorem PEqualNP.Outside.L_meta_157324 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721348345137164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_157324.circuit, PEqualNP.Outside.L_meta_157324.fanIn,
    by decide, PEqualNP.Outside.L_meta_157324.evaluates⟩
