import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158418_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158418_aux

theorem PEqualNP.Outside.L_meta_158418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7726646169359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158418_aux.witness, PEqualNP.Outside.L_meta_158418_aux.basis, by decide, ?_⟩
  decide +kernel
