import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152864

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (14767515318610870512 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_152864

theorem PEqualNP.Outside.L_meta_152864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14767515318610870512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152864.circuit, PEqualNP.Outside.L_meta_152864.fanIn,
    by decide, PEqualNP.Outside.L_meta_152864.evaluates⟩
