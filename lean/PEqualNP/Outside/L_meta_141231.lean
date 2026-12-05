import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141231_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141231_aux

theorem PEqualNP.Outside.L_meta_141231 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56075093016576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_141231_aux.witness, PEqualNP.Outside.L_meta_141231_aux.basis, by decide, ?_⟩
  decide +kernel
