import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170836_aux

theorem PEqualNP.Outside.L_meta_170836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754016683073784832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170836_aux.witness, PEqualNP.Outside.L_meta_170836_aux.basis, by decide, ?_⟩
  decide +kernel
