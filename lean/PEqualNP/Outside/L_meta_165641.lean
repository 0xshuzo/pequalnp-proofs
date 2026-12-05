import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165641_aux

theorem PEqualNP.Outside.L_meta_165641 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135463353599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165641_aux.witness, PEqualNP.Outside.L_meta_165641_aux.basis, by decide, ?_⟩
  decide +kernel
