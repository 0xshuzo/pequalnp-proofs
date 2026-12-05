import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158420_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 3]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158420_aux

theorem PEqualNP.Outside.L_meta_158420 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859414899712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158420_aux.witness, PEqualNP.Outside.L_meta_158420_aux.basis, by decide, ?_⟩
  decide +kernel
