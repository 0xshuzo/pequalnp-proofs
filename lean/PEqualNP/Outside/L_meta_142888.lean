import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142888_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [1, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142888_aux

theorem PEqualNP.Outside.L_meta_142888 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258963184776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142888_aux.witness, PEqualNP.Outside.L_meta_142888_aux.basis, by decide, ?_⟩
  decide +kernel
