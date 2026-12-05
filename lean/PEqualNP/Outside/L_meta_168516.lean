import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168516_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168516_aux

theorem PEqualNP.Outside.L_meta_168516 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433981653976740341 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168516_aux.witness, PEqualNP.Outside.L_meta_168516_aux.basis, by decide, ?_⟩
  decide +kernel
