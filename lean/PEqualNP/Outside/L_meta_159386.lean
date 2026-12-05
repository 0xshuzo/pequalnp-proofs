import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159386_aux

theorem PEqualNP.Outside.L_meta_159386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12286007252892033152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159386_aux.witness, PEqualNP.Outside.L_meta_159386_aux.basis, by decide, ?_⟩
  decide +kernel
