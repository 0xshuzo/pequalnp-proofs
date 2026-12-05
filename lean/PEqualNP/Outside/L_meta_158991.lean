import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158991_aux

theorem PEqualNP.Outside.L_meta_158991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872295447291953152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158991_aux.witness, PEqualNP.Outside.L_meta_158991_aux.basis, by decide, ?_⟩
  decide +kernel
