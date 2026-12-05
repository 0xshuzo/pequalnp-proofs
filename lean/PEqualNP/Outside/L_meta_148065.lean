import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148065_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148065_aux

theorem PEqualNP.Outside.L_meta_148065 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431296240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148065_aux.witness, PEqualNP.Outside.L_meta_148065_aux.basis, by decide, ?_⟩
  decide +kernel
