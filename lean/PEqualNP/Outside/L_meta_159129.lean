import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159129_aux

theorem PEqualNP.Outside.L_meta_159129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148821211273298000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159129_aux.witness, PEqualNP.Outside.L_meta_159129_aux.basis, by decide, ?_⟩
  decide +kernel
