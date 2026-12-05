import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159347_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 0]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159347_aux

theorem PEqualNP.Outside.L_meta_159347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446720893771049664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159347_aux.witness, PEqualNP.Outside.L_meta_159347_aux.basis, by decide, ?_⟩
  decide +kernel
