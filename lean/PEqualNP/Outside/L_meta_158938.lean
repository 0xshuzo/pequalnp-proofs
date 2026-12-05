import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158938_aux

theorem PEqualNP.Outside.L_meta_158938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374461076310266129 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158938_aux.witness, PEqualNP.Outside.L_meta_158938_aux.basis, by decide, ?_⟩
  decide +kernel
