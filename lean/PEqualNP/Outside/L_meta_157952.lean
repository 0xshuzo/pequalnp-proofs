import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157952_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157952_aux

theorem PEqualNP.Outside.L_meta_157952 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4093637631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157952_aux.witness, PEqualNP.Outside.L_meta_157952_aux.basis, by decide, ?_⟩
  decide +kernel
