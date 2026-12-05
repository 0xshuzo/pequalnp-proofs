import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159396_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159396_aux

theorem PEqualNP.Outside.L_meta_159396 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373838739026739200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159396_aux.witness, PEqualNP.Outside.L_meta_159396_aux.basis, by decide, ?_⟩
  decide +kernel
