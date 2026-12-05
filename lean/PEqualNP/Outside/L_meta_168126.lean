import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168126_aux

theorem PEqualNP.Outside.L_meta_168126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940234392227020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_168126_aux.witness, PEqualNP.Outside.L_meta_168126_aux.basis, by decide, ?_⟩
  decide +kernel
