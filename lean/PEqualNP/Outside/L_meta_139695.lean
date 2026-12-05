import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139695_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139695_aux

theorem PEqualNP.Outside.L_meta_139695 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443366322436046643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_139695_aux.witness, PEqualNP.Outside.L_meta_139695_aux.basis, by decide, ?_⟩
  decide +kernel
