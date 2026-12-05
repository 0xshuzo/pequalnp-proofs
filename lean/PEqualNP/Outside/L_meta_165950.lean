import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165950_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165950_aux

theorem PEqualNP.Outside.L_meta_165950 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473176031769133056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165950_aux.witness, PEqualNP.Outside.L_meta_165950_aux.basis, by decide, ?_⟩
  decide +kernel
