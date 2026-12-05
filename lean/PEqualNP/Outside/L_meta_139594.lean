import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139594_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 1]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [4, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139594_aux

theorem PEqualNP.Outside.L_meta_139594 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432107379212156928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_139594_aux.witness, PEqualNP.Outside.L_meta_139594_aux.basis, by decide, ?_⟩
  decide +kernel
