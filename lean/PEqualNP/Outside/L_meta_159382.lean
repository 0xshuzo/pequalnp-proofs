import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159382_aux

theorem PEqualNP.Outside.L_meta_159382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4243639296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159382_aux.witness, PEqualNP.Outside.L_meta_159382_aux.basis, by decide, ?_⟩
  decide +kernel
