import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147858_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147858_aux

theorem PEqualNP.Outside.L_meta_147858 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395207225917632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147858_aux.witness, PEqualNP.Outside.L_meta_147858_aux.basis, by decide, ?_⟩
  decide +kernel
