import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168566

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [5, 10]⟩], 11⟩

private theorem fanIn : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 10000 in
private theorem evaluates : ∀ x : Fin 6 → Bool,
    circuit.eval (List.ofFn x) = (18210582960476782592 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168566

theorem PEqualNP.Outside.L_meta_168566 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18210582960476782592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168566.circuit, PEqualNP.Outside.L_meta_168566.fanIn,
    by decide, PEqualNP.Outside.L_meta_168566.evaluates⟩
