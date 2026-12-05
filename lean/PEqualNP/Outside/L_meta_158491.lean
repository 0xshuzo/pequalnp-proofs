import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158491_aux

theorem PEqualNP.Outside.L_meta_158491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6340786801837277184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158491_aux.witness, PEqualNP.Outside.L_meta_158491_aux.basis, by decide, ?_⟩
  decide +kernel
