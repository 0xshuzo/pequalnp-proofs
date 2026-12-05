import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [7, 6]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139503_aux

theorem PEqualNP.Outside.L_meta_139503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817604040785920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139503_aux.witness, PEqualNP.Outside.L_meta_139503_aux.basis, by decide, ?_⟩
  decide +kernel
