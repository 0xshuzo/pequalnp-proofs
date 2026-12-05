import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159146_aux

theorem PEqualNP.Outside.L_meta_159146 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (49258875407280815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159146_aux.witness, PEqualNP.Outside.L_meta_159146_aux.basis, by decide, ?_⟩
  decide +kernel
