import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159328_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159328_aux

theorem PEqualNP.Outside.L_meta_159328 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294966476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159328_aux.witness, PEqualNP.Outside.L_meta_159328_aux.basis, by decide, ?_⟩
  decide +kernel
