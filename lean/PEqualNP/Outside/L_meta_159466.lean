import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159466_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159466_aux

theorem PEqualNP.Outside.L_meta_159466 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449958201282527232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_159466_aux.witness, PEqualNP.Outside.L_meta_159466_aux.basis, by decide, ?_⟩
  decide +kernel
