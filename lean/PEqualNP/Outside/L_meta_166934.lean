import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166934_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166934_aux

theorem PEqualNP.Outside.L_meta_166934 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715177615360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166934_aux.witness, PEqualNP.Outside.L_meta_166934_aux.basis, by decide, ?_⟩
  decide +kernel
