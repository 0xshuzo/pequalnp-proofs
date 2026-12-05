import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140485_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140485_aux

theorem PEqualNP.Outside.L_meta_140485 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699749183938625536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140485_aux.witness, PEqualNP.Outside.L_meta_140485_aux.basis, by decide, ?_⟩
  decide +kernel
