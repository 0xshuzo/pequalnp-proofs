import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150735_aux

theorem PEqualNP.Outside.L_meta_150735 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17533062354404717329 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150735_aux.witness, PEqualNP.Outside.L_meta_150735_aux.basis, by decide, ?_⟩
  decide +kernel
