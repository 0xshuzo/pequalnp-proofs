import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166686_aux

theorem PEqualNP.Outside.L_meta_166686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048186259701760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166686_aux.witness, PEqualNP.Outside.L_meta_166686_aux.basis, by decide, ?_⟩
  decide +kernel
