import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147013_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147013_aux

theorem PEqualNP.Outside.L_meta_147013 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (792364154068402175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_147013_aux.witness, PEqualNP.Outside.L_meta_147013_aux.basis, by decide, ?_⟩
  decide +kernel
