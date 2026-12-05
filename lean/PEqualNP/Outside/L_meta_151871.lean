import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151871_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151871_aux

theorem PEqualNP.Outside.L_meta_151871 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655114952911093760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151871_aux.witness, PEqualNP.Outside.L_meta_151871_aux.basis, by decide, ?_⟩
  decide +kernel
