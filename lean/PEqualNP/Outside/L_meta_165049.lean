import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165049_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165049_aux

theorem PEqualNP.Outside.L_meta_165049 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557374593601372160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165049_aux.witness, PEqualNP.Outside.L_meta_165049_aux.basis, by decide, ?_⟩
  decide +kernel
