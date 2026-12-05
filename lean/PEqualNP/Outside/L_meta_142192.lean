import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142192_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142192_aux

theorem PEqualNP.Outside.L_meta_142192 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069549328392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142192_aux.witness, PEqualNP.Outside.L_meta_142192_aux.basis, by decide, ?_⟩
  decide +kernel
