import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165568_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165568_aux

theorem PEqualNP.Outside.L_meta_165568 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6848390638569414400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165568_aux.witness, PEqualNP.Outside.L_meta_165568_aux.basis, by decide, ?_⟩
  decide +kernel
