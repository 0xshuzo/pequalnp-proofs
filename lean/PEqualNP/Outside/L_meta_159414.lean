import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159414_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159414_aux

theorem PEqualNP.Outside.L_meta_159414 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507982723754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159414_aux.witness, PEqualNP.Outside.L_meta_159414_aux.basis, by decide, ?_⟩
  decide +kernel
