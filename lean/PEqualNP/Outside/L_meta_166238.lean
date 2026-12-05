import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166238_aux

theorem PEqualNP.Outside.L_meta_166238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1528784568474097151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166238_aux.witness, PEqualNP.Outside.L_meta_166238_aux.basis, by decide, ?_⟩
  decide +kernel
