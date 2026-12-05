import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159133_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [5]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159133_aux

theorem PEqualNP.Outside.L_meta_159133 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4786169837453567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159133_aux.witness, PEqualNP.Outside.L_meta_159133_aux.basis, by decide, ?_⟩
  decide +kernel
