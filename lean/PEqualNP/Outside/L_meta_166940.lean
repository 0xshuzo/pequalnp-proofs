import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166940_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166940_aux

theorem PEqualNP.Outside.L_meta_166940 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373785760554601676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166940_aux.witness, PEqualNP.Outside.L_meta_166940_aux.basis, by decide, ?_⟩
  decide +kernel
