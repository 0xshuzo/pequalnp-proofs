import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148064_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148064_aux

theorem PEqualNP.Outside.L_meta_148064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462590142906368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148064_aux.witness, PEqualNP.Outside.L_meta_148064_aux.basis, by decide, ?_⟩
  decide +kernel
