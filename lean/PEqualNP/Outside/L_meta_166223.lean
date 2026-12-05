import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166223_aux

theorem PEqualNP.Outside.L_meta_166223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027758848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166223_aux.witness, PEqualNP.Outside.L_meta_166223_aux.basis, by decide, ?_⟩
  decide +kernel
