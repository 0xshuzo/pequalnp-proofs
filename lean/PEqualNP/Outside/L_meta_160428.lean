import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160428

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (18446479117176999685 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_160428

theorem PEqualNP.Outside.L_meta_160428 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479117176999685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_160428.circuit, PEqualNP.Outside.L_meta_160428.fanIn,
    by decide, PEqualNP.Outside.L_meta_160428.evaluates⟩
