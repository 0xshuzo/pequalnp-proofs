import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158992_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158992_aux

theorem PEqualNP.Outside.L_meta_158992 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (75887777154309 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158992_aux.witness, PEqualNP.Outside.L_meta_158992_aux.basis, by decide, ?_⟩
  decide +kernel
