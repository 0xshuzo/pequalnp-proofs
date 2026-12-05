import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165077_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165077_aux

theorem PEqualNP.Outside.L_meta_165077 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915778310758203392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165077_aux.witness, PEqualNP.Outside.L_meta_165077_aux.basis, by decide, ?_⟩
  decide +kernel
