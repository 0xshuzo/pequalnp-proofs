import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168769_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168769_aux

theorem PEqualNP.Outside.L_meta_168769 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709538316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_168769_aux.witness, PEqualNP.Outside.L_meta_168769_aux.basis, by decide, ?_⟩
  decide +kernel
