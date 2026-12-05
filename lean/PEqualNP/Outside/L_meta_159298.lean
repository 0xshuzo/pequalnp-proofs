import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159298_aux

theorem PEqualNP.Outside.L_meta_159298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363065413205098495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159298_aux.witness, PEqualNP.Outside.L_meta_159298_aux.basis, by decide, ?_⟩
  decide +kernel
