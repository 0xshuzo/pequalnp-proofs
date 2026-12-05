import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156737

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.and, [1, 2]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (47851476193640576 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156737

theorem PEqualNP.Outside.L_meta_156737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851476193640576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_156737.circuit, PEqualNP.Outside.L_meta_156737.fanIn,
    by decide, PEqualNP.Outside.L_meta_156737.evaluates⟩
