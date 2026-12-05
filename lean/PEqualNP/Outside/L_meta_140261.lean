import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140261_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140261_aux

theorem PEqualNP.Outside.L_meta_140261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5570815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140261_aux.witness, PEqualNP.Outside.L_meta_140261_aux.basis, by decide, ?_⟩
  decide +kernel
