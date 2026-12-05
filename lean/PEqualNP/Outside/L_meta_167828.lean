import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167828_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167828_aux

theorem PEqualNP.Outside.L_meta_167828 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467813806283161600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167828_aux.witness, PEqualNP.Outside.L_meta_167828_aux.basis, by decide, ?_⟩
  decide +kernel
