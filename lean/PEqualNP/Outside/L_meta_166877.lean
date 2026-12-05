import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166877_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166877_aux

theorem PEqualNP.Outside.L_meta_166877 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6269010682759348224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166877_aux.witness, PEqualNP.Outside.L_meta_166877_aux.basis, by decide, ?_⟩
  decide +kernel
