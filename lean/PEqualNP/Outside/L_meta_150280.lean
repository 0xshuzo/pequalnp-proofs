import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150280_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150280_aux

theorem PEqualNP.Outside.L_meta_150280 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614212083912716046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_150280_aux.witness, PEqualNP.Outside.L_meta_150280_aux.basis, by decide, ?_⟩
  decide +kernel
