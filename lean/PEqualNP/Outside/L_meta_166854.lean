import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166854_aux

theorem PEqualNP.Outside.L_meta_166854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3980970136361189183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_166854_aux.witness, PEqualNP.Outside.L_meta_166854_aux.basis, by decide, ?_⟩
  decide +kernel
