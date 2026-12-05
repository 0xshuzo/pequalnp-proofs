import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141559_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141559_aux

theorem PEqualNP.Outside.L_meta_141559 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017507639609536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_141559_aux.witness, PEqualNP.Outside.L_meta_141559_aux.basis, by decide, ?_⟩
  decide +kernel
