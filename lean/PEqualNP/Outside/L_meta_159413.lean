import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159413_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159413_aux

theorem PEqualNP.Outside.L_meta_159413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505387919802416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159413_aux.witness, PEqualNP.Outside.L_meta_159413_aux.basis, by decide, ?_⟩
  decide +kernel
