import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159478_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159478_aux

theorem PEqualNP.Outside.L_meta_159478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438018349429489663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159478_aux.witness, PEqualNP.Outside.L_meta_159478_aux.basis, by decide, ?_⟩
  decide +kernel
