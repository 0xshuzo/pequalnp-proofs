import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167175_aux

theorem PEqualNP.Outside.L_meta_167175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18355263310414217215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167175_aux.witness, PEqualNP.Outside.L_meta_167175_aux.basis, by decide, ?_⟩
  decide +kernel
