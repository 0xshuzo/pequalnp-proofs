import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158819_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158819_aux

theorem PEqualNP.Outside.L_meta_158819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148838455566995455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158819_aux.witness, PEqualNP.Outside.L_meta_158819_aux.basis, by decide, ?_⟩
  decide +kernel
