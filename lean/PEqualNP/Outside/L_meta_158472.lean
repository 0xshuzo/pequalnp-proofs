import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158472_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158472_aux

theorem PEqualNP.Outside.L_meta_158472 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403892214168064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158472_aux.witness, PEqualNP.Outside.L_meta_158472_aux.basis, by decide, ?_⟩
  decide +kernel
