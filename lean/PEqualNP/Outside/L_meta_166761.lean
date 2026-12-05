import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166761_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166761_aux

theorem PEqualNP.Outside.L_meta_166761 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072902135775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166761_aux.witness, PEqualNP.Outside.L_meta_166761_aux.basis, by decide, ?_⟩
  decide +kernel
