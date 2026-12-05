import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157678_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157678_aux

theorem PEqualNP.Outside.L_meta_157678 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374348925222650106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157678_aux.witness, PEqualNP.Outside.L_meta_157678_aux.basis, by decide, ?_⟩
  decide +kernel
