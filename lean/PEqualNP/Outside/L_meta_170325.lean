import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170325

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.and, [3, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (225177699667148 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170325

theorem PEqualNP.Outside.L_meta_170325 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225177699667148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170325.circuit, PEqualNP.Outside.L_meta_170325.fanIn,
    by decide, PEqualNP.Outside.L_meta_170325.evaluates⟩
