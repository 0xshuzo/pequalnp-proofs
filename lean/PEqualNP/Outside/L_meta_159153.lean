import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159153_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.and, [10, 6]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159153_aux

theorem PEqualNP.Outside.L_meta_159153 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587279482159562751 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159153_aux.witness, PEqualNP.Outside.L_meta_159153_aux.basis, by decide, ?_⟩
  decide +kernel
