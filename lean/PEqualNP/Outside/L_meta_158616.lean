import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158616_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158616_aux

theorem PEqualNP.Outside.L_meta_158616 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281472114098175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158616_aux.witness, PEqualNP.Outside.L_meta_158616_aux.basis, by decide, ?_⟩
  decide +kernel
