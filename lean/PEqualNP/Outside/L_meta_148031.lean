import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148031_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148031_aux

theorem PEqualNP.Outside.L_meta_148031 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207353455673344000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148031_aux.witness, PEqualNP.Outside.L_meta_148031_aux.basis, by decide, ?_⟩
  decide +kernel
