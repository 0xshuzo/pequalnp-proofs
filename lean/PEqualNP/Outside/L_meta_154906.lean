import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154906

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (17863237543385298918 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154906

theorem PEqualNP.Outside.L_meta_154906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17863237543385298918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154906.circuit, PEqualNP.Outside.L_meta_154906.fanIn,
    by decide, PEqualNP.Outside.L_meta_154906.evaluates⟩
