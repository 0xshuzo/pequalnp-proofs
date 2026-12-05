import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159083_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 4]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159083_aux

theorem PEqualNP.Outside.L_meta_159083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779573202942 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159083_aux.witness, PEqualNP.Outside.L_meta_159083_aux.basis, by decide, ?_⟩
  decide +kernel
