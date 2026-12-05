import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145901_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145901_aux

theorem PEqualNP.Outside.L_meta_145901 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (876190040268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145901_aux.witness, PEqualNP.Outside.L_meta_145901_aux.basis, by decide, ?_⟩
  decide +kernel
