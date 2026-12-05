import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169387_aux

theorem PEqualNP.Outside.L_meta_169387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17307597460963602480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_169387_aux.witness, PEqualNP.Outside.L_meta_169387_aux.basis, by decide, ?_⟩
  decide +kernel
