import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158852_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158852_aux

theorem PEqualNP.Outside.L_meta_158852 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19140593707958464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158852_aux.witness, PEqualNP.Outside.L_meta_158852_aux.basis, by decide, ?_⟩
  decide +kernel
