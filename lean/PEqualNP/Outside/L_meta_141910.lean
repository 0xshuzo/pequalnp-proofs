import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141910_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [7, 0]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141910_aux

theorem PEqualNP.Outside.L_meta_141910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403899456662186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141910_aux.witness, PEqualNP.Outside.L_meta_141910_aux.basis, by decide, ?_⟩
  decide +kernel
