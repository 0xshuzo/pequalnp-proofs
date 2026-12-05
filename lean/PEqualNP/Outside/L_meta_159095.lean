import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159095_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [9, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159095_aux

theorem PEqualNP.Outside.L_meta_159095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487548812545 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_159095_aux.witness, PEqualNP.Outside.L_meta_159095_aux.basis, by decide, ?_⟩
  decide +kernel
