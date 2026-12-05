import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [12, 11]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169363_aux

theorem PEqualNP.Outside.L_meta_169363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14935419905376601413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_169363_aux.witness, PEqualNP.Outside.L_meta_169363_aux.basis, by decide, ?_⟩
  decide +kernel
