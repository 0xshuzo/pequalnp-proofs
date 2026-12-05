import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165057_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165057_aux

theorem PEqualNP.Outside.L_meta_165057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15728832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165057_aux.witness, PEqualNP.Outside.L_meta_165057_aux.basis, by decide, ?_⟩
  decide +kernel
