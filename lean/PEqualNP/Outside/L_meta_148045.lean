import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148045_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [5, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148045_aux

theorem PEqualNP.Outside.L_meta_148045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073658171392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148045_aux.witness, PEqualNP.Outside.L_meta_148045_aux.basis, by decide, ?_⟩
  decide +kernel
