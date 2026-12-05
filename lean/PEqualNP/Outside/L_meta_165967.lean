import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165967_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165967_aux

theorem PEqualNP.Outside.L_meta_165967 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687728033595391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165967_aux.witness, PEqualNP.Outside.L_meta_165967_aux.basis, by decide, ?_⟩
  decide +kernel
