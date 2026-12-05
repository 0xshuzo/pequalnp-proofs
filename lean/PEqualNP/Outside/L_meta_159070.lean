import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159070_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [12, 2]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159070_aux

theorem PEqualNP.Outside.L_meta_159070 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902824189954420976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159070_aux.witness, PEqualNP.Outside.L_meta_159070_aux.basis, by decide, ?_⟩
  decide +kernel
