import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158533_aux

theorem PEqualNP.Outside.L_meta_158533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422748885990113280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158533_aux.witness, PEqualNP.Outside.L_meta_158533_aux.basis, by decide, ?_⟩
  decide +kernel
