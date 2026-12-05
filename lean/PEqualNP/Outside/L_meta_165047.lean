import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165047_aux

theorem PEqualNP.Outside.L_meta_165047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374464298815807487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165047_aux.witness, PEqualNP.Outside.L_meta_165047_aux.basis, by decide, ?_⟩
  decide +kernel
