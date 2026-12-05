import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158882_aux

theorem PEqualNP.Outside.L_meta_158882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818291235594400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158882_aux.witness, PEqualNP.Outside.L_meta_158882_aux.basis, by decide, ?_⟩
  decide +kernel
