import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158904_aux

theorem PEqualNP.Outside.L_meta_158904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (51552977100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158904_aux.witness, PEqualNP.Outside.L_meta_158904_aux.basis, by decide, ?_⟩
  decide +kernel
