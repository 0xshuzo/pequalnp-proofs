import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158854_aux

theorem PEqualNP.Outside.L_meta_158854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11741728656218849280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158854_aux.witness, PEqualNP.Outside.L_meta_158854_aux.basis, by decide, ?_⟩
  decide +kernel
