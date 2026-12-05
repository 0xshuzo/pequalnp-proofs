import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158460_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158460_aux

theorem PEqualNP.Outside.L_meta_158460 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226332609846181887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158460_aux.witness, PEqualNP.Outside.L_meta_158460_aux.basis, by decide, ?_⟩
  decide +kernel
