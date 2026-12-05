import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158496_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158496_aux

theorem PEqualNP.Outside.L_meta_158496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9869788703377361032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158496_aux.witness, PEqualNP.Outside.L_meta_158496_aux.basis, by decide, ?_⟩
  decide +kernel
