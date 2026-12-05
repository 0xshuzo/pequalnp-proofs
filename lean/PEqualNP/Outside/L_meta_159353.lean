import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159353_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159353_aux

theorem PEqualNP.Outside.L_meta_159353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9982791528315027456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159353_aux.witness, PEqualNP.Outside.L_meta_159353_aux.basis, by decide, ?_⟩
  decide +kernel
