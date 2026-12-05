import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148084_aux

theorem PEqualNP.Outside.L_meta_148084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361623820232859808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_148084_aux.witness, PEqualNP.Outside.L_meta_148084_aux.basis, by decide, ?_⟩
  decide +kernel
