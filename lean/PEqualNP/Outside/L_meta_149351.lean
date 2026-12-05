import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [5, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149351_aux

theorem PEqualNP.Outside.L_meta_149351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441394949640421376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149351_aux.witness, PEqualNP.Outside.L_meta_149351_aux.basis, by decide, ?_⟩
  decide +kernel
