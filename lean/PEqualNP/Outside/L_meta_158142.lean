import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158142

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (17723341288935260160 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158142

theorem PEqualNP.Outside.L_meta_158142 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723341288935260160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_158142.circuit, PEqualNP.Outside.L_meta_158142.fanIn,
    by decide, PEqualNP.Outside.L_meta_158142.evaluates⟩
