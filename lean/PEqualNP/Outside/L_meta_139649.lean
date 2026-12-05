import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139649_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139649_aux

theorem PEqualNP.Outside.L_meta_139649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18691982889216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139649_aux.witness, PEqualNP.Outside.L_meta_139649_aux.basis, by decide, ?_⟩
  decide +kernel
