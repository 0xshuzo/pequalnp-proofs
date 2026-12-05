import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140244_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140244_aux

theorem PEqualNP.Outside.L_meta_140244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750637402049776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140244_aux.witness, PEqualNP.Outside.L_meta_140244_aux.basis, by decide, ?_⟩
  decide +kernel
