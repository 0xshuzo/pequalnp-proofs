import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165904_aux

theorem PEqualNP.Outside.L_meta_165904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158484986472453444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165904_aux.witness, PEqualNP.Outside.L_meta_165904_aux.basis, by decide, ?_⟩
  decide +kernel
