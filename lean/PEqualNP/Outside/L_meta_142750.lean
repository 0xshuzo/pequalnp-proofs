import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142750_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [1, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142750_aux

theorem PEqualNP.Outside.L_meta_142750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257813403648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142750_aux.witness, PEqualNP.Outside.L_meta_142750_aux.basis, by decide, ?_⟩
  decide +kernel
