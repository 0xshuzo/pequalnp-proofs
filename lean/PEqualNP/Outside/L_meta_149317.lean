import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149317_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149317_aux

theorem PEqualNP.Outside.L_meta_149317 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (193509751566335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149317_aux.witness, PEqualNP.Outside.L_meta_149317_aux.basis, by decide, ?_⟩
  decide +kernel
