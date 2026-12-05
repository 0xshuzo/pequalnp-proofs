import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158468

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.and, [2, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (429266927474774015 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158468

theorem PEqualNP.Outside.L_meta_158468 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (429266927474774015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_158468.circuit, PEqualNP.Outside.L_meta_158468.fanIn,
    by decide, PEqualNP.Outside.L_meta_158468.evaluates⟩
