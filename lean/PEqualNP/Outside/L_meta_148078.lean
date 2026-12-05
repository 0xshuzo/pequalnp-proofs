import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148078_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148078_aux

theorem PEqualNP.Outside.L_meta_148078 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12664033915011313599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_148078_aux.witness, PEqualNP.Outside.L_meta_148078_aux.basis, by decide, ?_⟩
  decide +kernel
