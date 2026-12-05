import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164699_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164699_aux

theorem PEqualNP.Outside.L_meta_164699 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (37383965778432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164699_aux.witness, PEqualNP.Outside.L_meta_164699_aux.basis, by decide, ?_⟩
  decide +kernel
