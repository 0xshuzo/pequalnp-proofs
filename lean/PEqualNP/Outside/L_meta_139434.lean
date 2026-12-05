import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139434_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139434_aux

theorem PEqualNP.Outside.L_meta_139434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294826985584066560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139434_aux.witness, PEqualNP.Outside.L_meta_139434_aux.basis, by decide, ?_⟩
  decide +kernel
