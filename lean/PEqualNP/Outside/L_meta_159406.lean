import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [11, 1]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159406_aux

theorem PEqualNP.Outside.L_meta_159406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395207427771584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159406_aux.witness, PEqualNP.Outside.L_meta_159406_aux.basis, by decide, ?_⟩
  decide +kernel
