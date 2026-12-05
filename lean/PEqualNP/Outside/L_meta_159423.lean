import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159423_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159423_aux

theorem PEqualNP.Outside.L_meta_159423 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900232540356334 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159423_aux.witness, PEqualNP.Outside.L_meta_159423_aux.basis, by decide, ?_⟩
  decide +kernel
