import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169256

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.and, [0, 2]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (5368996884058899 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169256

theorem PEqualNP.Outside.L_meta_169256 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5368996884058899 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_169256.circuit, PEqualNP.Outside.L_meta_169256.fanIn,
    by decide, PEqualNP.Outside.L_meta_169256.evaluates⟩
