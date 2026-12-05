import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159375_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159375_aux

theorem PEqualNP.Outside.L_meta_159375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18394107432713649984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159375_aux.witness, PEqualNP.Outside.L_meta_159375_aux.basis, by decide, ?_⟩
  decide +kernel
