import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158933_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158933_aux

theorem PEqualNP.Outside.L_meta_158933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1531011939205857087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158933_aux.witness, PEqualNP.Outside.L_meta_158933_aux.basis, by decide, ?_⟩
  decide +kernel
