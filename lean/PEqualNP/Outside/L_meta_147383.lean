import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147383_aux

theorem PEqualNP.Outside.L_meta_147383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414944512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147383_aux.witness, PEqualNP.Outside.L_meta_147383_aux.basis, by decide, ?_⟩
  decide +kernel
