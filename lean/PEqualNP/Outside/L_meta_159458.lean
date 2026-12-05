import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159458_aux

theorem PEqualNP.Outside.L_meta_159458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14700029559202434048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159458_aux.witness, PEqualNP.Outside.L_meta_159458_aux.basis, by decide, ?_⟩
  decide +kernel
