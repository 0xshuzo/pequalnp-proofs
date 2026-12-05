import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170089_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170089_aux

theorem PEqualNP.Outside.L_meta_170089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120537676031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_170089_aux.witness, PEqualNP.Outside.L_meta_170089_aux.basis, by decide, ?_⟩
  decide +kernel
