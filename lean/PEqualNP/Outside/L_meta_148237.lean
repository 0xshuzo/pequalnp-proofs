import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.or, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148237_aux

theorem PEqualNP.Outside.L_meta_148237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446706544285306060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148237_aux.witness, PEqualNP.Outside.L_meta_148237_aux.basis, by decide, ?_⟩
  decide +kernel
