import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169581_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169581_aux

theorem PEqualNP.Outside.L_meta_169581 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920160651023220736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169581_aux.witness, PEqualNP.Outside.L_meta_169581_aux.basis, by decide, ?_⟩
  decide +kernel
