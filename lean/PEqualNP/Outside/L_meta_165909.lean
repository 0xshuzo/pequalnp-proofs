import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165909_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 2]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165909_aux

theorem PEqualNP.Outside.L_meta_165909 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577549349669306368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165909_aux.witness, PEqualNP.Outside.L_meta_165909_aux.basis, by decide, ?_⟩
  decide +kernel
