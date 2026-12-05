import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167013

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [3, 2]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (18081952506755153920 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167013

theorem PEqualNP.Outside.L_meta_167013 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18081952506755153920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167013.circuit, PEqualNP.Outside.L_meta_167013.fanIn,
    by decide, PEqualNP.Outside.L_meta_167013.evaluates⟩
