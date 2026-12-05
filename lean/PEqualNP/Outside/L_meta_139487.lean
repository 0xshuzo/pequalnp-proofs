import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139487_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 4]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139487_aux

theorem PEqualNP.Outside.L_meta_139487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537229990625280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139487_aux.witness, PEqualNP.Outside.L_meta_139487_aux.basis, by decide, ?_⟩
  decide +kernel
