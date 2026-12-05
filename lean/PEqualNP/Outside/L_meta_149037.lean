import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149037_aux

theorem PEqualNP.Outside.L_meta_149037 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708433183240683605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149037_aux.witness, PEqualNP.Outside.L_meta_149037_aux.basis, by decide, ?_⟩
  decide +kernel
