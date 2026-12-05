import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159290_aux

theorem PEqualNP.Outside.L_meta_159290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69539815502643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159290_aux.witness, PEqualNP.Outside.L_meta_159290_aux.basis, by decide, ?_⟩
  decide +kernel
