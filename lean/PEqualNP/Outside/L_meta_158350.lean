import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158350_aux

theorem PEqualNP.Outside.L_meta_158350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325025769540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158350_aux.witness, PEqualNP.Outside.L_meta_158350_aux.basis, by decide, ?_⟩
  decide +kernel
