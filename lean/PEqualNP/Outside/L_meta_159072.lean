import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159072_aux

theorem PEqualNP.Outside.L_meta_159072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650318871833275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159072_aux.witness, PEqualNP.Outside.L_meta_159072_aux.basis, by decide, ?_⟩
  decide +kernel
