import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.or, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157317_aux

theorem PEqualNP.Outside.L_meta_157317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073541713920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157317_aux.witness, PEqualNP.Outside.L_meta_157317_aux.basis, by decide, ?_⟩
  decide +kernel
