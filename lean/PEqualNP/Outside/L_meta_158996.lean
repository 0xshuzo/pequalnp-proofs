import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158996_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158996_aux

theorem PEqualNP.Outside.L_meta_158996 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158996_aux.witness, PEqualNP.Outside.L_meta_158996_aux.basis, by decide, ?_⟩
  decide +kernel
