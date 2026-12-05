import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158846_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158846_aux

theorem PEqualNP.Outside.L_meta_158846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383616130764 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158846_aux.witness, PEqualNP.Outside.L_meta_158846_aux.basis, by decide, ?_⟩
  decide +kernel
