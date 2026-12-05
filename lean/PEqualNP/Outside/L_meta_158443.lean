import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158443_aux

theorem PEqualNP.Outside.L_meta_158443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374347834368379904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158443_aux.witness, PEqualNP.Outside.L_meta_158443_aux.basis, by decide, ?_⟩
  decide +kernel
