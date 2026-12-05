import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158565_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158565_aux

theorem PEqualNP.Outside.L_meta_158565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073655877631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158565_aux.witness, PEqualNP.Outside.L_meta_158565_aux.basis, by decide, ?_⟩
  decide +kernel
