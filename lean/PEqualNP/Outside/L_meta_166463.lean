import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166463_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166463_aux

theorem PEqualNP.Outside.L_meta_166463 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658492655578906624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166463_aux.witness, PEqualNP.Outside.L_meta_166463_aux.basis, by decide, ?_⟩
  decide +kernel
