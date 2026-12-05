import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141913_aux

theorem PEqualNP.Outside.L_meta_141913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221746281941019391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141913_aux.witness, PEqualNP.Outside.L_meta_141913_aux.basis, by decide, ?_⟩
  decide +kernel
