import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166767_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166767_aux

theorem PEqualNP.Outside.L_meta_166767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (206416128245759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166767_aux.witness, PEqualNP.Outside.L_meta_166767_aux.basis, by decide, ?_⟩
  decide +kernel
