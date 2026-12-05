import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159344_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159344_aux

theorem PEqualNP.Outside.L_meta_159344 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47288380213952648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159344_aux.witness, PEqualNP.Outside.L_meta_159344_aux.basis, by decide, ?_⟩
  decide +kernel
