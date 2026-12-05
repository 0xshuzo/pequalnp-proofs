import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [11, 1]⟩,
    ⟨.or, [12, 8]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159138_aux

theorem PEqualNP.Outside.L_meta_159138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413124895069736840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159138_aux.witness, PEqualNP.Outside.L_meta_159138_aux.basis, by decide, ?_⟩
  decide +kernel
