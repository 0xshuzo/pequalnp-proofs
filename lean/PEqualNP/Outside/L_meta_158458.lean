import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158458_aux

theorem PEqualNP.Outside.L_meta_158458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723165736263046485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158458_aux.witness, PEqualNP.Outside.L_meta_158458_aux.basis, by decide, ?_⟩
  decide +kernel
