import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159481_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159481_aux

theorem PEqualNP.Outside.L_meta_159481 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297792072092125371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159481_aux.witness, PEqualNP.Outside.L_meta_159481_aux.basis, by decide, ?_⟩
  decide +kernel
