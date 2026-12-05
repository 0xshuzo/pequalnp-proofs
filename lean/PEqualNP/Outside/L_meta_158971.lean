import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158971_aux

theorem PEqualNP.Outside.L_meta_158971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302853189998791680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158971_aux.witness, PEqualNP.Outside.L_meta_158971_aux.basis, by decide, ?_⟩
  decide +kernel
