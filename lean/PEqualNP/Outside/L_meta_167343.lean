import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167343

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (67555089637703935 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167343

theorem PEqualNP.Outside.L_meta_167343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67555089637703935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167343.circuit, PEqualNP.Outside.L_meta_167343.fanIn,
    by decide, PEqualNP.Outside.L_meta_167343.evaluates⟩
