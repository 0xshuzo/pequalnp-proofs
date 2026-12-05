import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165056_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩,
    ⟨.and, [11, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165056_aux

theorem PEqualNP.Outside.L_meta_165056 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125176457082765056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_165056_aux.witness, PEqualNP.Outside.L_meta_165056_aux.basis, by decide, ?_⟩
  decide +kernel
