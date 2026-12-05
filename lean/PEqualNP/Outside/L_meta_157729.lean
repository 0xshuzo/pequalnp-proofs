import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157729_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157729_aux

theorem PEqualNP.Outside.L_meta_157729 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070756700159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_157729_aux.witness, PEqualNP.Outside.L_meta_157729_aux.basis, by decide, ?_⟩
  decide +kernel
