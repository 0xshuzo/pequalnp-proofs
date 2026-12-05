import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142426_aux

theorem PEqualNP.Outside.L_meta_142426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073422958314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142426_aux.witness, PEqualNP.Outside.L_meta_142426_aux.basis, by decide, ?_⟩
  decide +kernel
