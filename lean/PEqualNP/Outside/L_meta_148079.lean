import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148079_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148079_aux

theorem PEqualNP.Outside.L_meta_148079 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542124553882828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148079_aux.witness, PEqualNP.Outside.L_meta_148079_aux.basis, by decide, ?_⟩
  decide +kernel
