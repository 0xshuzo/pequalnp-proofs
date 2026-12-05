import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159235

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (18446743708632874939 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_159235

theorem PEqualNP.Outside.L_meta_159235 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743708632874939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159235.circuit, PEqualNP.Outside.L_meta_159235.fanIn,
    by decide, PEqualNP.Outside.L_meta_159235.evaluates⟩
