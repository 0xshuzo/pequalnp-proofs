import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169585_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.and, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169585_aux

theorem PEqualNP.Outside.L_meta_169585 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113385999761408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169585_aux.witness, PEqualNP.Outside.L_meta_169585_aux.basis, by decide, ?_⟩
  decide +kernel
