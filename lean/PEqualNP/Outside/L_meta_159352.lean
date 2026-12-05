import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159352_aux

theorem PEqualNP.Outside.L_meta_159352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3688716307792983024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159352_aux.witness, PEqualNP.Outside.L_meta_159352_aux.basis, by decide, ?_⟩
  decide +kernel
