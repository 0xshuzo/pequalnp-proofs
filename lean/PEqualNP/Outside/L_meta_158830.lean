import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.and, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158830_aux

theorem PEqualNP.Outside.L_meta_158830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472275313511116848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158830_aux.witness, PEqualNP.Outside.L_meta_158830_aux.basis, by decide, ?_⟩
  decide +kernel
