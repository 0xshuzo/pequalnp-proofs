import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164591

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 11]⟩], 12⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (6872316422312121685 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164591

theorem PEqualNP.Outside.L_meta_164591 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316422312121685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_164591.circuit, PEqualNP.Outside.L_meta_164591.fanIn,
    by decide, PEqualNP.Outside.L_meta_164591.evaluates⟩
