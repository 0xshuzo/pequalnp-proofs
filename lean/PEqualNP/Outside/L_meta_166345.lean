import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [8, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166345_aux

theorem PEqualNP.Outside.L_meta_166345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369901404781215743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166345_aux.witness, PEqualNP.Outside.L_meta_166345_aux.basis, by decide, ?_⟩
  decide +kernel
