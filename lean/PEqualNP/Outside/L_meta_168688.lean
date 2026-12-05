import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168688_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168688_aux

theorem PEqualNP.Outside.L_meta_168688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787125866115911760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168688_aux.witness, PEqualNP.Outside.L_meta_168688_aux.basis, by decide, ?_⟩
  decide +kernel
