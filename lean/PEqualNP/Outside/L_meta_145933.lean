import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145933_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145933_aux

theorem PEqualNP.Outside.L_meta_145933 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837570565786828 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_145933_aux.witness, PEqualNP.Outside.L_meta_145933_aux.basis, by decide, ?_⟩
  decide +kernel
