import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157723_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157723_aux

theorem PEqualNP.Outside.L_meta_157723 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348818172313514 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157723_aux.witness, PEqualNP.Outside.L_meta_157723_aux.basis, by decide, ?_⟩
  decide +kernel
