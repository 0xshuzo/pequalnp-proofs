import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159085_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159085_aux

theorem PEqualNP.Outside.L_meta_159085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688504376925631264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159085_aux.witness, PEqualNP.Outside.L_meta_159085_aux.basis, by decide, ?_⟩
  decide +kernel
