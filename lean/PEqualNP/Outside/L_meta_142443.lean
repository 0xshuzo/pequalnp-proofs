import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142443_aux

theorem PEqualNP.Outside.L_meta_142443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639212082997930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142443_aux.witness, PEqualNP.Outside.L_meta_142443_aux.basis, by decide, ?_⟩
  decide +kernel
