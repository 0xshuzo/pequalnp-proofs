import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 0]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140284_aux

theorem PEqualNP.Outside.L_meta_140284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658117352746560170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140284_aux.witness, PEqualNP.Outside.L_meta_140284_aux.basis, by decide, ?_⟩
  decide +kernel
