import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165574_aux

theorem PEqualNP.Outside.L_meta_165574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689347710935310882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165574_aux.witness, PEqualNP.Outside.L_meta_165574_aux.basis, by decide, ?_⟩
  decide +kernel
