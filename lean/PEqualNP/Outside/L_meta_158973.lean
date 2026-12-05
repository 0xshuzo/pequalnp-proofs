import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158973_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158973_aux

theorem PEqualNP.Outside.L_meta_158973 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6147501797319988565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158973_aux.witness, PEqualNP.Outside.L_meta_158973_aux.basis, by decide, ?_⟩
  decide +kernel
