import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159140_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159140_aux

theorem PEqualNP.Outside.L_meta_159140 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850789001625610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159140_aux.witness, PEqualNP.Outside.L_meta_159140_aux.basis, by decide, ?_⟩
  decide +kernel
