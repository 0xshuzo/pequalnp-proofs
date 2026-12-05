import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157489

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (12297641736699310320 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157489

theorem PEqualNP.Outside.L_meta_157489 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736699310320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157489.circuit, PEqualNP.Outside.L_meta_157489.fanIn,
    by decide, PEqualNP.Outside.L_meta_157489.evaluates⟩
