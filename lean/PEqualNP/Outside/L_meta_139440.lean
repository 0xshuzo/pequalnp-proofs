import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139440_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139440_aux

theorem PEqualNP.Outside.L_meta_139440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700593624975081475 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139440_aux.witness, PEqualNP.Outside.L_meta_139440_aux.basis, by decide, ?_⟩
  decide +kernel
