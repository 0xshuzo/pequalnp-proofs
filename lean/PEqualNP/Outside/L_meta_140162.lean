import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.and, [0, 6]⟩], 7⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140162_aux

theorem PEqualNP.Outside.L_meta_140162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113388281462784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140162_aux.witness, PEqualNP.Outside.L_meta_140162_aux.basis, by decide, ?_⟩
  decide +kernel
