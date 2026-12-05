import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139421_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_139421_aux

theorem PEqualNP.Outside.L_meta_139421 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197820544737665024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_139421_aux.witness, PEqualNP.Outside.L_meta_139421_aux.basis, by decide, ?_⟩
  decide +kernel
