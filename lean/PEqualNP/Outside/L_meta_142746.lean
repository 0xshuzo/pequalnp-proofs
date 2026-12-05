import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142746_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142746_aux

theorem PEqualNP.Outside.L_meta_142746 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17307597460963590144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142746_aux.witness, PEqualNP.Outside.L_meta_142746_aux.basis, by decide, ?_⟩
  decide +kernel
