import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159193_aux

theorem PEqualNP.Outside.L_meta_159193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16915778315053170687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159193_aux.witness, PEqualNP.Outside.L_meta_159193_aux.basis, by decide, ?_⟩
  decide +kernel
