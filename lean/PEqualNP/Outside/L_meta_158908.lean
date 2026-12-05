import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158908_aux

theorem PEqualNP.Outside.L_meta_158908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12614493563200188415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158908_aux.witness, PEqualNP.Outside.L_meta_158908_aux.basis, by decide, ?_⟩
  decide +kernel
