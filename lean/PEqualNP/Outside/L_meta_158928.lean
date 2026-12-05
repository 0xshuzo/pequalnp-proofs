import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158928_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158928_aux

theorem PEqualNP.Outside.L_meta_158928 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747825328800582911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158928_aux.witness, PEqualNP.Outside.L_meta_158928_aux.basis, by decide, ?_⟩
  decide +kernel
