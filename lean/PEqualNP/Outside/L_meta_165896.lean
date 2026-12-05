import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165896_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165896_aux

theorem PEqualNP.Outside.L_meta_165896 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470682005503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165896_aux.witness, PEqualNP.Outside.L_meta_165896_aux.basis, by decide, ?_⟩
  decide +kernel
