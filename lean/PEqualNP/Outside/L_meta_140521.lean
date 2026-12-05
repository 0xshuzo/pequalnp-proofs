import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140521_aux

theorem PEqualNP.Outside.L_meta_140521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641733061222946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_140521_aux.witness, PEqualNP.Outside.L_meta_140521_aux.basis, by decide, ?_⟩
  decide +kernel
