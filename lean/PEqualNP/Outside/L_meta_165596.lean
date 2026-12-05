import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165596_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165596_aux

theorem PEqualNP.Outside.L_meta_165596 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445056301885686010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165596_aux.witness, PEqualNP.Outside.L_meta_165596_aux.basis, by decide, ?_⟩
  decide +kernel
